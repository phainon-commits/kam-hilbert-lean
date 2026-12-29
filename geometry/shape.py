"""Enclose the first fold and certify the complete complex inverse disc.

This script only uses exact rational tests. The higher-dimensional certificate
is supplied by fold/curve.py. To run independently, use the archived scalar
projection and compare it with the regenerated one in the mass workflow.
"""
import sys, json
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
HERE=Path(__file__).resolve().parent
ALPHA=F(11,14)
D=2*ALPHA


def decimal(v,places,lower):
    q=v*10**places
    k=q.numerator//q.denominator if lower else -((-q.numerator)//q.denominator)
    a,b=divmod(abs(k),10**places)
    return ('-' if k<0 else '')+str(a)+'.'+str(b).zfill(places)


def interval(a,b,places=22):
    assert a<=b
    return [decimal(a,places,True),decimal(b,places,False)]


def sqrt_enclosure(v,places=55):
    assert v>=0
    y=10**places
    k=isqrt(v.numerator*y*y//v.denominator)
    assert k*k*v.denominator<=v.numerator*y*y<(k+1)**2*v.denominator
    return F(k,y),F(k+1,y)


def to_mass(klo,khi):
    r,s=sqrt_enclosure(F(2))
    assert 0<=klo<=khi<F(1,2)
    return (F(1,2)-khi)/s,(F(1,2)-klo)/r


def project(data):
    assert data['unit']==1<<184 and data['width']=='11/10'
    report={k:data[k] for k in ('n','unit','a','source','residual','counts')}
    report['tails']={k:h['T'] for k,h in data['accepted'].items()}
    report['response']={k:h['g0'] for k,h in data['accepted'].items()}
    return report


def inverse_series(record):
    n=record['n']
    assert n>=128 and n%2==0
    a=record['a']
    assert len(a)==n+1 and not any(a[0::2])
    q=F(0)
    c=[]
    for b in a[1::2]:
        q=F(b,record['unit'])+D*q
        c.append(q)
    assert len(c)==n//2 and c[0]==1 and c[1]<0
    for j,v in enumerate(c):
        assert v-(D*c[j-1] if j else 0)==F(a[2*j+1],record['unit'])
    tails={}
    for s,T in record['tails'].items():
        y=F(s)
        assert 0<y and D*y*y<1 and F(T)>0
        tails[y]=(F(T)+D*abs(c[-1])*y**(n+1))/(1-D*y*y)
    return c,tails


def bounds(tails,r,d=0):
    # Coefficient-norm Cauchy bound at radius r.
    assert d in (0,1,2,3)
    return min((1,1,2,6)[d]*t/(y-r)**d for y,t in tails.items() if y>r or (d==0 and y==r))


def estimate(c,tails,r):
    # Negative nonleading coefficients can only help. A single certified
    # inequality bounds the angular minimum and the real concavity.
    higher=sum(j*j*(2*j+1)*max(0,v)*r**(2*j-2) for j,v in enumerate(c) if j>=2)
    cost,y=min((18*t/(y**3*(1-(r/y)**2)**3),y) for y,t in tails.items() if y>r)
    gap=-3*c[1]-higher-cost
    print("Shape",str(r),"at",str(y),"positive coefficients",sum(v>0 for v in c[2:]),
          "higher",decimal(higher,12,False),"tail",decimal(cost,14,False),
          "gap",decimal(gap,12,True),flush=True)
    return gap,cost,higher,y


def at(c,u,k=0):
    # Derivatives of P(u)=u sum c_j u^(2j).
    q=F(0)
    s=u*u
    for j in range(len(c)-1,-1,-1):
        a=c[j]
        if k>=1:
            a*=2*j+1
        if k>=2:
            a*=2*j
        q=q*s+a
    if k==2:
        assert u>0
        return q/u
    return q if k else q*u


def curvature(c,tails,lo,hi):
    assert 0<lo<=hi
    cost=bounds(tails,hi,2)
    left=right=F(0)
    for j,v in enumerate(c[1:],1):
        a=v*2*j*(2*j+1)
        b,e=a*lo**(2*j-1),a*hi**(2*j-1)
        left+=min(b,e)
        right+=max(b,e)
    return left-cost,right+cost


def bracket(c,tails,lo,hi,order,increasing,value=F(0)):
    # Maintain opposite certified strict signs at the two ends.
    direction=1 if increasing else -1
    def sign(u):
        z=direction*(at(c,u,order)-value)
        error=bounds(tails,u,order)
        return 1 if z>error else -1 if z< -error else 0
    assert sign(lo)==-1 and sign(hi)==1,(order,value,lo,hi)
    for _ in range(146):
        for m in ((lo+hi)/2,(3*lo+hi)/4,(lo+3*hi)/4):
            w=sign(m)
            if w:
                if w==1:
                    hi=m
                else:
                    lo=m
                break
        else:
            break
    assert sign(lo)==-1 and sign(hi)==1
    return lo,hi


def locate(c,tails,R):
    a,b=bracket(c,tails,F(36,100),F(37,100),1,False)
    assert b<R
    middle=(a+b)/2
    low,high=curvature(c,tails,a,b)
    assert high<0
    point=at(c,middle)
    offset=bounds(tails,middle)
    xl=point-offset
    xh=point+offset+max(-low,high)*(b-a)**2/8
    kl,kh=ALPHA*a*a,ALPHA*b*b
    # Coefficient in front of -sqrt(1-b/b*) in the even drift.
    factor_l=D*a*sqrt_enclosure(xl/(-low))[0]
    factor_h=D*b*sqrt_enclosure(xh/(-high))[1]
    result=dict(u=interval(a,b),x=interval(xl,xh),kappa=interval(kl,kh),
                mass=interval(*to_mass(kl,kh)),curvature=interval(low,high),
                puiseux=interval(factor_l,factor_h),squared_radius=interval(xl**2,xh**2))
    print("Simple fold",json.dumps(result),flush=True)
    assert F('0.30318')<xl<xh<F('0.30320')
    assert F('0.369')<a<b<F('0.37')
    return result,a,b


def double_point(c,tails,R,record,target,left,right):
    assert target>0
    y=max(tails)
    g=F(record['response'][str(y)])
    roots=[]
    for l,h,inc in ((F(0),left,True),(right,R,False)):
        a,b=bracket(c,tails,l,h,0,inc,target)
        kl,kh=ALPHA*a*a,ALPHA*b*b
        derivative=at(c,b if inc else a,1)*(1 if inc else -1)-bounds(tails,b,1)
        assert derivative>0
        response=(1-2*kh)*derivative*(4*g/(5*y))/D
        dist2=response**2/(1+2*target**2)
        roots.append(dict(u=interval(a,b),kappa=interval(kl,kh),mass=interval(*to_mass(kl,kh)),
                          absolute_slope=decimal(derivative,12,True),
                          response_lower=decimal(response,12,True),
                          mean_square_lower=decimal(dist2,12,True)))
    print("Two resonant masses",str(target),json.dumps(roots),flush=True)
    assert F(roots[0]['mass'][0])>F(roots[1]['mass'][1])
    return roots


def verify(record):
    c,tails=inverse_series(record)
    radii=[F(i,1000) for i in (371,380,390,395,400,405) if F(i,1000)<max(tails)]
    data={r:estimate(c,tails,r) for r in radii}
    R=max(r for r,(gap,*_) in data.items() if gap>0)
    gap,cost,higher,y=data[R]
    assert R>=F(39,100)
    record_fold,a,b=locate(c,tails,R)
    low=at(c,R)-bounds(tails,R)
    high=at(c,R)+bounds(tails,R)
    assert 0<low<high<F(3,10)
    values={'n':record['n'],'source':record['source'],'residual':record['residual'],
            'radius':str(R),'auxiliary_radius':str(y),'gap_lower':decimal(gap,12,True),
            'tail_upper':decimal(cost,14,False),'positive_upper':decimal(higher,12,False),
            'x_at_radius':interval(low,high),'fold':record_fold,'double':{}}
    for v in (F(29,100),F(59,200),F(3,10),F(151,500),F(303,1000)):
        if v>high:
            # Choose brackets about the critical point, with certified endpoints.
            left=F(36,100) if v<F('0.30249') else F('0.369')
            right=F(37,100)
            values['double'][str(v)]=double_point(c,tails,R,record,v,left,right)
    assert '3/10' in values['double']
    bad=c.copy()
    bad[2]=F(40)
    assert estimate(bad,tails,R)[0]<0
    print("Rejected a reversed curvature test case")
    return values


if __name__=="__main__":
    assert __debug__
    for name in sys.argv[1:]:
        raw=json.loads(Path(name).read_text())
        record=project(raw)
        ref=HERE/'reference'/('curve-'+str(record['n'])+'.json')
        if Path(name).resolve()!=ref.resolve():
            assert Path(name).read_bytes()==ref.read_bytes(), "different full certificate"
            print("Full raw certificate reproduced byte for byte")
        else:
            print("Using published scalar inputs. The mass workflow rebuilds them.")
        result=verify(record)
        Path(f"geometry-{record['n']}.json").write_text(json.dumps(result,indent=2)+'\n')

