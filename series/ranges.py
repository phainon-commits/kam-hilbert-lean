"""Directed rational bounds for a single analytic mass branch.

Uses only integers and Fraction arithmetic. A lower bound for the real part
on a complex disc is obtained by Chebyshev expansion and Bernstein subdivision.
"""
from fractions import Fraction as F
from pathlib import Path
from math import comb, factorial, isqrt, lcm
import json

ALPHA=F(11,14)
SCALE=10**65


def floor_at(q, digits=19):
    return F(q.numerator*10**digits//q.denominator,10**digits)


def dec(q, digits=18, lower=True):
    z=q.numerator*10**digits
    n=z//q.denominator if lower else -((-z)//q.denominator)
    a,b=divmod(abs(n),10**digits)
    return ('-' if n<0 else '')+str(a)+'.'+str(b).zfill(digits)


def cosine_lower(row,depth=18):
    """Lower bound of Re(sum_j row[j] z^j) on |z|<=1 for real row.

    At t=(1+cos(theta))/2, cos(j theta) equals
    sum_i (-1)^(j-i) C(2j,2i) t^i (1-t)^(j-i). Homogenize to
    degree m. All Bernstein coefficients share the denominator den.
    """
    m=len(row)-1
    base=lcm(*(x.denominator for x in row))
    scaled=[x.numerator*(base//x.denominator) for x in row]
    h=[0]*(m+1)
    for j,v in enumerate(scaled):
        elevate=[comb(m-j,k) for k in range(m-j+1)]
        for i in range(j+1):
            b=v*comb(2*j,2*i)*(-1)**(j-i)
            for k,c in enumerate(elevate):
                h[i+k]+=b*c
    den=base*factorial(m)
    h=[v*(factorial(m)//comb(m,i)) for i,v in enumerate(h)]
    assert F(h[-1],den)==sum(row)
    assert F(h[0],den)==sum(v*(-1)**i for i,v in enumerate(row))
    # The convex hull gives the proof at every leaf. The global point
    # estimate is used only to decide whether refinement is useful.
    near=min(F(h[0],den),F(h[-1],den))
    def visit(h,d,level):
        nonlocal near
        lo=F(min(h),d)
        if level==0 or lo>=near-F(1,10**9):
            return lo
        left,right=[],[]
        for shift in range(m,-1,-1):
            left.append(h[0]<<shift)
            right.append(h[-1]<<shift)
            h=[a+b for a,b in zip(h,h[1:])]
        new=d<<m
        near=min(near,F(left[-1],new))
        return min(visit(left,new,level-1),visit(right[::-1],new,level-1))
    return floor_at(visit(h,den,depth))


def interval(row,a,b):
    """Horner, x in [a,b] nonnegative, all endpoints scaled by SCALE."""
    assert 0<=a<=b
    u=v=0
    for lo,hi in reversed(row):
        u=lo+u*(a if u>=0 else b)//SCALE
        v=hi-((-v)*(b if v>=0 else a)//SCALE)
    return u,v


def tracking_arrays(report):
    D=report['means'][0]
    U=report['unit']
    M=report['numerator']
    assert all(t==0 for _,t in D) and all(x==0 for x,_ in D[1::2])
    assert not any(M[1::2]) and M[0]==0
    det=[(x*SCALE//(U*U),-((-x*SCALE)//(U*U))) for x,_ in D[::2]]
    root=isqrt(2*SCALE**2)
    num=[(SCALE,SCALE)]
    for x in M[2::2]:
        a,b=sorted((x*root,x*(root+1)))
        num.append((a//(2*U),-((-b)//(2*U))))
    return det,num


def separate(arrays,h,parts=256):
    x=h['X']
    det,num=arrays
    z=x*x*SCALE/parts
    ratio=1
    for j in range(parts):
        a=z*j
        b=z*(j+1)
        lo=a.numerator//a.denominator
        hi=-((-b.numerator)//b.denominator)
        d,D=interval(det,lo,hi)
        B,_=interval(num,lo,hi)
        assert d>0 and B>0
        # B^2 / (D_hi*(1+2*b_hi)) rounded down after taking the root.
        ratio=min(ratio,F(isqrt((B*SCALE)**2//(D*(SCALE+2*hi))),SCALE))
    m=1/h['J0']-h['osc']
    assert 0<m<=1
    size=1+h['c']+2*F(99,70)*x*h['t']
    beta=floor_at(ratio-size*h['osc']/(2*m*m)-h['H']/2)
    assert 0<beta<1
    lo,hi=0,1414214
    while lo+1<hi:
        j=(lo+hi)//2
        z=F(j,10**6)**2
        if z<2 and beta*beta>z-z*z/4:
            lo=j
        else:
            hi=j
    eta=F(lo,10**6)
    assert eta>0 and eta**2<2 and beta**2>eta**2-eta**4/4
    return beta,eta


def evidence(report):
    # Only the displayed scalar data are rounded for output.
    U=report['unit']
    assert not any(report['kappa'][1::2])
    f=[F(v,U) for v in report['kappa'][::2]]
    assert f[0]==0
    fix=abs(ALPHA-f[1])
    f[1]=ALPHA
    arrays=tracking_arrays(report)
    table={F(x):{k:F(v) for k,v in h.items()} for x,h in report['accepted'].items()}
    Y=max(table)
    Z=Y*Y
    TY=table[Y]['T']-fix*Z
    assert TY>0
    for X,h in sorted(table.items()):
        assert h['X']==X
        S=X*X
        T=h['T']-fix*S
        assert T>0
        # The signed point value and normalized mass ratio use the
        # re-anchored series (constant term exactly 11/14).
        v=[y*S**j for j,y in enumerate(f[1:])]
        center=sum(v)
        delta=T/S
        data=dict(x=str(X),ratio=[dec(center-delta,46),dec(center+delta,46,False)],
                  kappa=[dec(S*center-T,48),dec(S*center+T,48,False)])
        assert center-delta>0 and S*center+T<F(1,2)
        beta,eta=separate(arrays,h)
        data.update(beta=str(beta),eta=str(eta))
        if X>=F(1,5) or X==F(1,25):
            lower=cosine_lower(v)
        else:
            lower=ALPHA-sum(map(abs,v[1:]))
        margin=floor_at(lower-delta)
        assert margin>0
        data['ratio_lower']=str(margin)
        if X<Y:
            # A derivative Cauchy bound uniform on |b|<=S.
            slope_error=TY/(Z-S)
            w=[(j+1)*u for j,u in enumerate(v)]
            low=cosine_lower(w) if X>=F(1,5) else ALPHA-sum(map(abs,w[1:]))
            slope=floor_at(low-slope_error)
            sup=-floor_at(-sum(map(abs,w))-slope_error)
            assert slope>0
            # Real derivative bounds use only negative higher coefficients.
            neg=[(j,q) for j,q in enumerate(f) if j>2 and q<0]
            monotone=f[2]+sum((j-1)*q*S**(j-2) for j,q in neg)-TY/(Z*(Z-S))
            convex=2*f[2]+sum(j*(j-1)*q*S**(j-2) for j,q in neg)-2*TY/(Z-S)**2
            data.update(real_quotient_derivative=str(floor_at(monotone)),
                        real_second_derivative=str(floor_at(convex)),
                        derivative_min_re=str(slope),derivative_max_abs=str(sup),
                        inverse=str(floor_at(S*margin)))
        yield data


def certify(report):
    assert __debug__, "assertions must be enabled"
    assert cosine_lower([F(0),F(0),F(1)])==-1  # interior minimum at cos theta=0
    assert cosine_lower([F(0),F(2),F(1)])<=F(-3,2)
    result={}
    for d in evidence(report):
        key=d["x"]
        result[key]=d
        pretty=' '.join(k+'='+dec(F(d[k]),6) for k in
            ('ratio_lower','eta','derivative_min_re','inverse',
             'real_quotient_derivative','real_second_derivative') if k in d)
        print("Range",key,pretty)
        if key in ('1/25','1/5','1/4','7/25','141/500'):
            print('Point ratio',key,*d['ratio'])
    n=report['n']
    Path(f'ranges-{n}.json').write_text(json.dumps(result,indent=2)+'\n')
    assert '1/5' in result and F(result['1/5']['eta'])>F(11,10)
    if n==160:
        assert '141/500' in result and F(result['7/25']['inverse'])>F(1,20)
        assert F(result['7/25']['real_quotient_derivative'])>0
        assert F(result['11/40']['real_second_derivative'])>0

