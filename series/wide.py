"""Check all Fourier coefficients of a dyadic approximate frame.

Inputs are integers, dyadics or rational numbers. No decision is made with
floating point. All residual coefficients lie in Q(sqrt(2)) times 1 or i.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from hashlib import sha256
import sys, json

S = 1 << 184
WIDTH = F(11,10)
GRID = 10**45
SQRT_HI = F(99,70)
FACES = ((1,1), (1,-1), (-1,1), (-1,-1))


def bound(a,b):
    """Absolute upper integer bound for a + b sqrt(2), including cancellation."""
    if b == 0:
        return abs(a)
    u=isqrt(2*b*b)
    v=a+(u if b>0 else -u)
    return max(abs(v),abs(v+(1 if b>0 else -1)))


def row_add(D,A,scale):
    for k,z in A.items():
        D[k]=D.get(k,0)+z*scale


def shift(A):
    out={}
    for (k,l),v in A.items():
        if not v:
            continue
        for i,j in FACES:
            key=k-i,l-j
            out[key]=out.get(key,0)+v
    return out


def validate(K,U):
    N=len(K)-1
    assert N%2==0 and 2<=N<=160
    assert len(U)==4 and K[0]==0 and not any(K[1::2])
    assert all(type(a) is int for a in K)
    h=sha256()
    h.update(f'{S}\n{K}\n'.encode())
    count=0
    for axis,C in enumerate(U):
        assert len(C)==N+1
        assert C[0]==({(0,0):S} if axis==0 else {})
        for n,row in enumerate(C):
            if n%2 != axis//2:
                assert not row
            if n:
                assert (0,0) not in row
            for (i,j),a in sorted(row.items()):
                assert max(abs(i),abs(j))<=n and i%2==j%2==n%2
                assert type(a) is int and a
                assert row[-i,-j]==(-a if axis in (1,2) else a)
                h.update(f'{axis} {n} {i} {j} {a}\n'.encode())
                count+=1
    return h.hexdigest(),count


def product_at(K, f, n):
    out={}
    for j in range(2,len(K),2):
        if 0<=n-j<len(f):
            row_add(out,f[n-j],K[j])
    return out


def residuals(K,U):
    """Direct substitution, denominator 8 S^2. Ranges include 0..N as well."""
    nmax=len(K)-1
    prev=[{} for _ in U]
    for n in range(2*nmax+2):
        current=[f[n] if n<=nmax else {} for f in U]
        kernel=[product_at(K,f,n) for f in U]
        first=(0,1) if n%2==0 else (2,3)
        for j in first:
            real,irr={},{}
            sign=1 if j in (0,3) else -1
            for (i,l),v in current[j].items():
                real[i,l]=8*S*sign*i*v
                irr[i,l]=8*S*sign*l*v
            if j==2:
                row_add(real,current[3],4*S)
            if j==3:
                row_add(real,current[2],-4*S)
            row_add(real,kernel[(1,0,3,2)[j]],(4,-4,-4,4)[j])
            row_add(irr,shift(prev[(2,3,0,1)[j]]),1 if j<2 else -1)
            yield n,j,real,irr
        for j in first:
            tmp={k:-2*v for k,v in kernel[j].items()}
            row_add(tmp,current[j],S)
            prev[j]=tmp


def inner(a,b):
    if len(a)>len(b):
        a,b=b,a
    return sum(v*b.get(k,0) for k,v in a.items())


def signed_means(U):
    """Return integer pairs for D0 and D0+N0, all divided by S^2.

    Imaginary Fourier components d,r are odd and w,t even in k.
    """
    N=len(U[0])-1
    det=[0]*(2*N+2)
    axis=[0]*(2*N+2)
    rad=[0]*(2*N+2)
    for p,col in enumerate(U):
        for i in range(p//2,N+1,2):
            for j in range(p//2,i+1,2):
                a=(2 if i!=j else 1)*inner(col[i],col[j])
                det[i+j]+=a
                if p>=2:
                    axis[i+j]-=2*a
    # <sqrt(2) x (sum of four exponentials) (imag_d imag_r + w t)>.
    # Reversal in k contributes a minus for the d,r pair only.
    for j in range(1,N+1,2):
        smix=shift(U[3][j])
        rmix=shift(U[2][j])
        for i in range(0,N+1,2):
            rad[i+j+1]+=inner(U[0][i],smix)-inner(U[1][i],rmix)
    return [(a,0) for a in det],[(a+b,c) for a,b,c in zip(det,axis,rad)]


def collect(K,U):
    N=len(K)-1
    source,count=validate(K,U)
    M=2*N+2
    weight=[WIDTH.numerator**k*WIDTH.denominator**(M-k) for k in range(M+1)]
    totals=[[0]*(2*N+2) for p in range(8)]
    for j,col in enumerate(U):
        for n in range(1,N+1):
            totals[j][n]=sum(abs(v)*weight[abs(i)+abs(l)] for (i,l),v in col[n].items())
    entries,low=0,0
    residue=sha256()
    for n,j,A,B in residuals(K,U):
        for k in sorted(A.keys()|B.keys()):
            a,b=A.get(k,0),B.get(k,0)
            if not (a or b):
                continue
            assert n%2==k[0]%2==k[1]%2==j//2
            assert max(map(abs,k))<=min(n,N+1)
            opposite=-k[0],-k[1]
            sign=-1 if j in (0,3) else 1
            assert A.get(opposite,0)==sign*a and B.get(opposite,0)==sign*b
            entries+=1
            low+=int(n<=N)
            residue.update(f'{n} {j} {k} {a} {b}\n'.encode())
            totals[4+j][n]+=bound(a,b)*weight[abs(k[0])+abs(k[1])]
    assert not any(totals[l][0] for l in range(4,8))
    polynomials=[(row,(S if j<4 else 8*S*S)*WIDTH.denominator**M)
                 for j,row in enumerate(totals)]
    numerator=[0]*(N+1)
    for j in range(1,N,2):
        numerator[j+1]=sum(U[3][j].get(k,0) for k in FACES)
    return dict(n=N,unit=S,width=str(WIDTH),kappa=K,numerator=numerator,
                counts=[count,entries,low],source=source,residual=residue.hexdigest(),
                data=polynomials,means=signed_means(U))


def recips(P,stop):
    """An approximate inverse. Its full convolution defect is checked separately."""
    assert tuple(P[0])==(S*S,0)
    v=[S]
    root=isqrt(2*S**4)
    for n in range(1,stop+1):
        if n%2:
            v.append(0)
            continue
        a=b=0
        for i in range(2,min(n+1,len(P)),2):
            a+=P[i][0]*v[n-i]
            b+=P[i][1]*v[n-i]
        v.append((-(a*S*S+b*root)+S**4//2)//S**4)
    return v


def combined(P,v,defect=False):
    out=[]
    for n in range(len(P)+len(v)-1):
        a=b=0
        for j in range(max(0,n-len(P)+1),min(len(v),n+1)):
            a+=P[n-j][0]*v[j]
            b+=P[n-j][1]*v[j]
        if defect and n==0:
            a-=S**3
        out.append(bound(a,b))
    return out,S**3


def inverse_data(report):
    D,H=report['means']
    AD=recips(D,2*report['n'])
    AH=recips(H,2*report['n'])
    return dict(det_num=(list(map(abs,AD)),S),det_err=combined(D,AD,True),
                axis_num=combined(D,AH),axis_err=combined(H,AH,True))


def up(y):
    return F(-(-y.numerator*GRID//y.denominator),GRID)


def series(row,den,x):
    v=0
    p,q=x.numerator,x.denominator
    r=1
    for a in reversed(row):
        v=p*v+r*a
        r*=q
    return up(F(v,den*(r//q)))


class Rejected(ValueError):
    pass


def need(c,why):
    if not c:
        raise Rejected(why)


def test(report,inv,x):
    n=report['n']
    c,d,r,t,ew,ed,er,et=[series(v,s,x) for v,s in report['data']]
    D,A,H,FH=(series(*inv[key],x) for key in ('det_num','det_err','axis_num','axis_err'))
    need(A<1 and FH<1,'inverse residual')
    J0,K=up(D/(1-A)),up(H/(1-FH))
    W,u=1+c,d+r+t
    osc=up(4*n*(1+SQRT_HI)*(W*ew+d*ed+r*er+t*et))
    need(J0*osc<1,'determinant oscillation')
    J=up(J0/(1-J0*osc))
    q=2*SQRT_HI*x*WIDTH**2
    N=up(2*(r*r+t*t+q*(d*r+W*t)))
    g0=-up(J0*J*osc*N-1/K)
    need(g0>0,'response mean')
    B0=up((1+q)*(1+2*u*(W+u)*J))
    p=up(2*(W+u)*J*(ew+ed+er+et))
    a=g0*4/5
    B=B0+g0/5
    M=up(1+B/a)
    Hsize=up(140*M*p)
    need(Hsize<1,'gauge size')
    need(B0*Hsize/(1-Hsize)<=g0/5,'mean variation')
    ratio=up(35*M*M*p/(1-Hsize))
    need(ratio<=F(1,4),'quadratic iteration')
    T=up(p/((1-ratio)*a))
    k=series(list(map(abs,report["kappa"])),S,x)
    need(k+T<F(1,2),'mass')
    return dict(X=x,c=c,d=d,r=r,t=t,k=k,det_defect=A,axis_defect=FH,
                J0=J0,K=K,osc=osc,J=J,g0=g0,B0=B0,p=p,H=Hsize,ratio=ratio,T=T,
                defect=ew+ed+er+et)


def explore(n):
    from predictor import build
    from matrix_check import verify as verify_matrix
    K,U=build(n)
    print("Predictor",n,"ready",flush=True)
    report=collect(K,U)
    verify_matrix(K,U,report,residuals)
    lock=json.loads(Path(__file__).with_name("lock.json").read_text())[str(n)]
    for field in ("source","residual","counts"):
        assert report[field]==lock[field],field
    inv=inverse_data(report)
    print("Digest",report["source"],report["residual"],report["counts"],flush=True)
    passes={}
    for a in (40,100,125,150,180,200,220,240,250,260,265,270,275,278,280,281,282,283,284,285,286,288,290,292,295,300,305,310,320,330):
        x=F(a,1000)
        try:
            data=test(report,inv,x)
        except Rejected as exc:
            print("Radius",x,"rejected:",exc,flush=True)
        else:
            passes[str(x)]={k:str(v) for k,v in data.items()}
            print("Verified",n,str(x),
                  *(f"{k}={float(data[k]):.6g}" for k in ('p','J0','g0','B0','H','T','k')),flush=True)
    report['accepted']=passes
    Path(f'wide-{n}.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    assert "1/5" in passes and lock['radius'] in passes
    from ranges import certify
    certify(report)


if __name__=='__main__':
    explore(int(sys.argv[1]))

