"""Directed integer intervals for two Fourier means in the posterior proof."""
from fractions import Fraction as F
from math import isqrt, lcm

UNIT=10**42
ZERO=(0,0)

def enclose(a,b):
    den=lcm(a.denominator,b.denominator)
    A=a.numerator*(den//a.denominator)*UNIT
    B=b.numerator*(den//b.denominator)*UNIT
    root=isqrt(2*B*B)
    # B sqrt(2) is an integer only for B=0.
    low=(A+(root if B>=0 else -root-1))//den
    exact=not B and A%den==0
    return low,low+(0 if exact else 1)

def add(L,R):
    return L[0]+R[0],L[1]+R[1]

def scale(q,L):
    return (q*L[0],q*L[1]) if q>=0 else (q*L[1],q*L[0])

def mul(L,R):
    a,b=L
    c,d=R
    values=a*c,a*d,b*c,b*d
    return min(values)//UNIT,-((-max(values))//UNIT)

def mean_bounds(data):
    X=F(data['radius'])
    n=data['n']
    powers=[X**i for i in range(n+1)]
    def collect(name):
        modes={}
        for degree,k,l,r,s in data["U"][name]:
            value=enclose(F(r)*powers[degree],F(s)*powers[degree])
            modes.setdefault((k,l),[]).append((degree,value))
        return modes
    w,d,r,t=(collect(name) for name in ('w','u_D','u_R','u_I'))
    det=[ZERO]*(2*n+2)
    axis=[ZERO]*(2*n+2)
    def term(dst,j,v):
        dst[j]=add(dst[j],v)
    def pairs(a,b,p=(0,0)):
        for (k,l),row in a.items():
            matching=b.get((-p[0]-k,-p[1]-l),())
            for i,u in row:
                for j,v in matching:
                    yield i+j,mul(u,v)
    for j,part in enumerate((w,d,r,t)):
        # d and r store imaginary coefficients, so each square has an extra minus.
        for degree,raw in pairs(part,part):
            value=scale(-1 if j in (1,2) else 1,raw)
            term(det,degree,value)
            if j>=2:
                term(axis,degree,scale(-2,value))
    term(det,0,(-UNIT,-UNIT))
    # q=-2 sqrt(2) x f. Its four coefficients at radius X are -X sqrt(2)/2.
    q=enclose(F(0),-X/2)
    for p in ((1,1),(1,-1),(-1,1),(-1,-1)):
        for U,V in ((d,r),(w,t)):
            # u_D u_R - w u_I = -(imag_D imag_R + w u_I).
            for degree,value in pairs(U,V,p):
                term(axis,degree+1,scale(-2,mul(q,value)))
    def norm(poly):
        return F(sum(max(-a,b) for a,b in poly),UNIT)
    return norm(det),norm(axis)

