"""Inequalities for the signs of all inverse Taylor coefficients.

A finite set of convolution blocks covers 1<=n<8192. A central-arc
argument covers every larger index. Only integers and fractions are used.
"""
import json
from pathlib import Path
from math import factorial
from fractions import Fraction as F
from shape import HERE, project, inverse_series, decimal

LIMIT=8192
BASE=21
PREC=10**22


def block_bounds(size,weights,pmin):
    """Positive recurrence for [z^k](1-sum a_j z^j)^(-2 size)."""
    val=[PREC]
    w=[(j,j*(2*size-1),a) for j,a in enumerate(weights) if j and a]
    for k in range(1,size+1):
        total=0
        for j,shift,a in w:
            if j>k:
                break
            total+=a*(k+shift)*val[k-j]
        val.append(total//(PREC*k))
    q=pmin**(2*size)
    return [((q.numerator*x*10**12)//(q.denominator*PREC)) for x in val[-2:]]


def check_small(c,s,pmin):
    assert c[0]==1 and all(v<0 for v in c[1:])
    weights=[0]+[int(-v*s**(2*j)*PREC) for j,v in enumerate(c) if j]
    assert all(x>=0 for x in weights)
    sizes=sorted({m*BASE**j for m in range(1,BASE) for j in range(3)
                  if m*BASE**j<LIMIT})
    blocks={}
    for m in sizes:
        bounds=block_bounds(m,weights,pmin)
        assert min(bounds)>10**9, (m,bounds)
        blocks[m]=bounds
    smallest=10**36
    for n in range(1,LIMIT):
        parts=[((n//BASE**j)%BASE)*BASE**j for j in range(3)]
        assert sum(parts)==n
        items=[m for m in parts if m]
        value=1
        for j,m in enumerate(items):
            value*=blocks[m][int(j>0)]
        assert sum(m-int(j==0) for j,m in enumerate(items))==n-1
        value*=10**(12*(3-len(items)))
        assert value>10**27
        smallest=min(smallest,value)
    print("Finite region",len(blocks),"blocks, weakest block",min(min(p) for p in blocks.values()),
          "in 1e-12 units, product lower",smallest,"in 1e-36 units",flush=True)
    return blocks,smallest


def verify(raw,geo):
    data=project(raw)
    assert data['source']==geo['source'] and data['residual']==geo['residual']
    c,tails=inverse_series(data)
    a,b=map(F,geo['fold']['u'])
    l,h=map(F,geo['fold']['x'])
    assert 0<a<b<F(37,100) and 0<l<h<a
    pmin,pmax=l/b,h/a
    err=min(t/a for y,t in tails.items() if y>b)
    rel=err/pmin
    direct=2*LIMIT*rel
    assert direct<1 and direct/(1-direct)<F(1,10**10)
    print("Perturbation of all finite coefficients <",decimal(direct/(1-direct),18,False))
    assert pmin>F(82028,100000)
    moments=[]
    for k in (2,3):
        poly=sum(abs(v)*(F(2*j+1,2)**k)*b**(2*j+1) for j,v in enumerate(c))
        tail=min(t*factorial(k)/(2*(1-b/y))**k for y,t in tails.items() if y>b)
        moments.append((poly+tail)/l)
    sigma=(-F(geo['fold']['curvature'][1]))*a*a/(4*h)
    print("Normalized angular moments",*[decimal(u,10,False) for u in moments],
          "second derivative at zero >",decimal(sigma,10,True),flush=True)
    assert moments[0]<3 and moments[1]<36 and sigma>F(17,10)
    q1,q2=-c[1]*a**2,-c[2]*a**4
    assert q1>F(5,100) and q1+2*q2>F(17,100)
    assert F(1,200)-F(1,240000)>F(49,10000)
    assert (q1+2*q2)*F(49,10000)-2*err>pmax/1250
    assert q1-2*err>pmax/1250
    # Outer tail <= pi*(1+1/1250)^(-2n). Check the base and the
    # successive ratio after multiplication by sqrt(n).
    w=1+F(1,1250)
    assert 4*91*100<w**(2*LIMIT)
    assert F(LIMIT+1,LIMIT)<w**4
    # Bounds for the near and middle arcs with t=theta sqrt(n).
    assert 90**2<LIMIT<91**2 and F(2,90)<F(1,10)
    assert F(17,20)-F(36,60)>=F(1,4)
    assert F(1,2)/(1+F(1,400))>F(49,100)
    assert (2+F(36*8,3))/90<F(11,10) and 1-F(11,10)**2/2>0
    assert (F(1,2)+F(36,24))/90<F(1,30) and 1-F(1,30)**2/2>F(99,100)
    # exp(-1.96)/1.96 < .08 from a positive Taylor partial sum.
    y=F(49,25)
    assert y*sum(y**j/factorial(j) for j in range(8))>F(25,2)
    assert F(1,2)*F(99,100)*F(1,4)-F(8,100)-F(1,100)>F(3,100)
    blocks,low=check_small(c,a,F(82028,100000))
    return dict(n=raw['n'],limit=LIMIT,base=BASE,lower_scaled_36=low,
                blocks_scaled_12=blocks,normalized_moments=[decimal(v,10,False) for v in moments],
                normalized_curvature=decimal(sigma,10,True),relative_error=decimal(rel,20,False))


if __name__=='__main__':
    assert __debug__
    raw=json.loads((HERE/'reference'/'curve-160.json').read_text())
    geo=json.loads((HERE/'reference'/'geometry-160.json').read_text())
    report=verify(raw,geo)
    Path('positive.json').write_text(json.dumps(report,indent=2)+'\n')
    print("Both regions verified. The analytic sign proof is in the monograph.")

