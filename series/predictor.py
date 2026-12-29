"""A dyadic predictor. Certification uses actual residuals at every order."""
from collections import defaultdict
from math import isqrt

UNIT = 2**184
ROOT = isqrt(2*UNIT**2)
ORIGIN = (0,0)
SHIFTS = ((-1,-1),(-1,1),(1,-1),(1,1))


def nearest(a,b):
    if not b:
        raise ArithmeticError("zero divisor in predictor")
    q=(2*abs(a)+abs(b))//(2*abs(b))
    return q if (a<0)==(b<0) else -q


def bump(f):
    g=defaultdict(int)
    for (a,b),v in f.items():
        for i,j in SHIFTS:
            g[a+i,b+j]+=v
    return {k:v for k,v in g.items() if v}


def axpy(g,f,u):
    if u:
        for k,v in f.items():
            g[k]=g.get(k,0)+u*v


def clean(f):
    return {k:v for k,v in f.items() if v}


def build(order):
    """Solve each Taylor equation approximately and round symmetrically."""
    assert order%2==0 and 2<=order<=160
    w,d,r,t=([{ORIGIN:UNIT}],[{}],[{}],[{}])
    columns=[w,d,r,t]
    mixed=[[bump(f[0])] for f in columns]
    K=[0]
    S=UNIT
    def direct(f,n):
        g={}
        for j in range(2,n,2):
            axpy(g,f[n-j],K[j])
        return {k:nearest(v,S) for k,v in g.items()}
    def tilted(pos,n):
        g={}
        axpy(g,mixed[pos][n-1],S)
        for j in range(2,n,2):
            axpy(g,mixed[pos][n-1-j],-2*K[j])
        return {k:nearest(v*ROOT,4*S*S) for k,v in g.items()}
    def nu(k):
        return S*k[0]+ROOT*k[1]
    for n in range(1,order+1):
        if n%2==0:
            a=direct(d,n)
            axpy(a,tilted(2,n),1)
            b=direct(w,n)
            axpy(b,tilted(3,n),-1)
            K.append(-b.pop(ORIGIN,0))
            assert a.pop(ORIGIN,0)==0
            w.append(clean({k:nearest(-v*S,2*nu(k)) for k,v in a.items()}))
            d.append(clean({k:nearest(-v*S,2*nu(k)) for k,v in b.items()}))
            r.append({})
            t.append({})
        else:
            a=direct(t,n)
            axpy(a,tilted(0,n),1)
            b=tilted(1,n)
            axpy(b,direct(r,n),-1)
            K.append(0)
            r1,t1={},{}
            for k in a.keys()|b.keys():
                u,v=a.get(k,0),b.get(k,0)
                z=nu(k)
                den=S*S-4*z*z
                r1[k]=nearest(S*(2*z*u-S*v),den)
                t1[k]=nearest(S*(S*u-2*z*v),den)
            r.append(clean(r1))
            t.append(clean(t1))
            w.append({})
            d.append({})
        for p,f in zip(mixed,columns):
            p.append(bump(f[n]))
    return K,columns

