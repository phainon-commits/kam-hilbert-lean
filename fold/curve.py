"""A second parametrization with kappa fixed and the forcing amplitude unknown."""
from fractions import Fraction as F
import json, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"series"))
from wide import S, WIDTH, SQRT_HI, combined, recips, up, series, need, Rejected
from predictor import nearest

C=F(11,14)


def inverses(report):
    N=report['n']
    D,H=report['D'],report['H']
    assert tuple(D[0])==(S*S,0)
    v=recips(D,2*N)
    w=[nearest(S**3,H[0])]
    for j in range(1,2*N+1):
        w.append(nearest(-sum(H[i]*w[j-i] for i in range(1,min(j+1,len(H)))),H[0]))
    return dict(det=(list(map(abs,v)),S),det_err=combined(D,v,True),
                response=combined(D,w),response_err=combined([(t,0) for t in H],w,True))


def test(report,inv,x):
    n=report['n']
    c,d,r,t,ew,ed,er,et=[series(v,s,x) for v,s in report['data']]
    h,i,j,k=(series(*inv[y],x) for y in ('det','det_err','response','response_err'))
    need(i<1 and k<1,'inverse residual')
    J0,K=up(h/(1-i)),up(SQRT_HI*j/(1-k))
    W,u=1+c,d+r+t
    osc=up(4*n*(1+SQRT_HI)*(W*ew+d*ed+r*er+t*et))
    need(J0*osc<1,'determinant oscillation')
    J=up(J0/(1-J0*osc))
    q=SQRT_HI*WIDTH**2
    num=up(2*q*(d*r+W*t))
    g0=-up(J0*J*osc*num-x/K)
    need(g0>0,'divided response')
    B0=up(q*(1+2*u*(W+u)*J))
    p=up(2*(W+u)*J*(ew+ed+er+et))
    lower=g0*4/5
    M=up(1+(B0+g0/5)/lower)
    G=up(140*M*p)
    need(G<1,'gauge size')
    need(B0*G/(1-G)<=g0/5,'mean variation')
    ratio=up(35*M*M*p/(1-G))
    need(ratio<=F(1,4),'quadratic iteration')
    T=up(p/((1-ratio)*lower))
    need(2*C*x*x<1,'mass')
    return dict(U=x,c=c,d=d,r=r,t=t,det_defect=i,response_defect=k,
                J0=J0,K=K,osc=osc,J=J,g0=g0,B0=B0,p=p,G=G,ratio=ratio,T=T,
                defect=ew+ed+er+et)


def point(A,u):
    b=F(0)
    db=F(0)
    for k in reversed(A):
        db=b+u*db
        b=F(k,S)+u*b
    d=1-2*C*u*u
    return b/d,(db*d+4*C*u*b)/d**2


def build(n):
    from predict import make
    from check import extract
    a,U=make(n)
    print("Predictor",n,"ready",flush=True)
    report=extract(a,U)
    del U
    inv=inverses(report)
    result={}
    for j in (100,150,200,225,250,275,300,310,320,330,335,340,345,350,355,
              360,365,370,375,380,385,390,395,400,405,410,420,430,440,450):
        u=F(j,1000)
        x,dx=point(a,u)
        try:
            h=test(report,inv,u)
            result[str(u)]={k:str(v) for k,v in h.items()}
            summary='PASS '+' '.join(k+'='+format(float(h[k]),'.4g')
                                     for k in ('g0','B0','p','G','T'))
        except Rejected as error:
            summary='reject '+str(error)
        print("Candidate",n,j,format(float(x),'.11f'),format(float(dx),'.8g'),summary,flush=True)
    report['accepted']=result
    Path(f'curve-{n}.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    lock=json.loads(Path(__file__).with_name('lock.json').read_text())[str(n)]
    assert '1/10' in result and lock['radius'] in result
    for k in ('source','residual','counts'):
        assert report[k]==lock[k],k
    print("Locked coefficients, all residuals and radius",lock['radius'])


if __name__=='__main__':
    assert __debug__
    build(int(sys.argv[1]))

