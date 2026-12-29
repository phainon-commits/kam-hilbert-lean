"""Generate an approximate frame on the branch kappa=(11/14)u^2.

This is only a preconditioner. All arithmetic defects, including those in
degrees one and two, will be recomputed by substitution into the equation.
"""
from predictor import UNIT as S, ROOT, ORIGIN, SHIFTS, nearest, bump, axpy, clean


def make(nmax):
    assert nmax%2==0 and 4<=nmax<=256
    w,d,r,t=([{ORIGIN:S}],[{}],[{}],[{}])
    U=[w,d,r,t]
    plane=[[bump(col[0])] for col in U]
    a=[0,S]

    def forcing(col,n):
        acc={}
        for j in range(1,min(n+1,len(a)),2):
            axpy(acc,plane[col][n-j],a[j])
        return {k:nearest(x*ROOT,4*S*S) for k,x in acc.items()}

    def axis(col,n):
        if n<2:
            return {}
        return {k:nearest(11*x,14) for k,x in U[col][n-2].items()}

    def freq(k):
        return S*k[0]+ROOT*k[1]

    for n in range(1,nmax+1):
        if n%2==0:
            upper=axis(1,n)
            lower=axis(0,n)
            axpy(upper,forcing(2,n),1)
            axpy(lower,forcing(3,n),-1)
            assert upper.pop(ORIGIN,0)==0
            lower.pop(ORIGIN,0)
            w.append(clean({k:nearest(-v*S,2*freq(k)) for k,v in upper.items()}))
            d.append(clean({k:nearest(-v*S,2*freq(k)) for k,v in lower.items()}))
            r.append({})
            t.append({})
            a.append(0)
        else:
            aa=axis(3,n)
            bb=forcing(1,n)
            axpy(aa,forcing(0,n),1)
            axpy(bb,axis(2,n),-1)
            rr,tt={},{}
            for k in aa.keys()|bb.keys():
                z=freq(k)
                v,y=aa.get(k,0),bb.get(k,0)
                den=S*S-4*z*z
                rr[k]=nearest(S*(2*z*v-S*y),den)
                tt[k]=nearest(S*(S*v-2*z*y),den)
            if n>1:
                # The next even axial compatibility condition is affine
                # in a[n]. Its slope involves t[1] twice.
                def proj(row):
                    return sum(row.get(k,0) for k in SHIFTS)
                mean=S*proj(tt)
                for j in range(3,n,2):
                    mean+=a[j]*proj(t[n+1-j])
                coeff=nearest(-mean,2*proj(t[1]))
                a.append(coeff)
                for k in SHIFTS:
                    rr[k]=rr.get(k,0)+nearest(coeff*r[1][k],S)
                    tt[k]=tt.get(k,0)+nearest(coeff*t[1][k],S)
            r.append(clean(rr))
            t.append(clean(tt))
            w.append({})
            d.append({})
        assert len(a)==max(2,n+1)
        for out,col in zip(plane,U):
            out.append(bump(col[n]))
    return a,U

