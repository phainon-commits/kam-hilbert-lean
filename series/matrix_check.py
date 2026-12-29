"""Independent 2-by-2 matrix reconstruction of the dyadic approximation.

Both coefficient routines work with integers. A quaternion Fourier mode
(w, i*d, i*r, t) is sent to the real matrix (w-r,-d-t;-d+t,w+r).
"""

DEN = 1 << 184
ZERO = (0,0,0,0)


def matrices(channels):
    out=[]
    for parts in zip(*channels):
        block={}
        for k in set().union(*parts):
            w,d,r,t=(p.get(k,0) for p in parts)
            block[k]=(w-r,-d-t,-d+t,w+r)
        out.append(block)
    return out


def check_residuals(mass,U,stream):
    """Combine (1-2 kappa) U before applying either left multiplication.
    Compare every matrix entry against the two independent residual projections.
    The real and sqrt(2) components are compared before any norm bound.
    """
    seen=0
    last={}
    for n in range(2*len(mass)):
        now=U[n] if n<len(U) else {}
        G={}
        for i in range(max(0,n+1-len(U)),min(n+1,len(mass))):
            q=DEN if i==0 else -2*mass[i]
            if q==0:
                continue
            for k,(a,b,c,d) in U[n-i].items():
                e,f,g,h=G.get(k,ZERO)
                G[k]=(e+q*a,f+q*b,g+q*c,h+q*d)
        off={}
        for (k,l),(a,b,c,d) in last.items():
            for m in ((k-1,l-1),(k-1,l+1),(k+1,l-1),(k+1,l+1)):
                e,f,g,h=off.get(m,ZERO)
                off[m]=(e-a,f-b,g+c,h+d)
        n0,j0,R0,I0=next(stream)
        n1,j1,R1,I1=next(stream)
        assert n0==n1==n and j0==2*(n%2) and j1==j0+1
        keys=G.keys() | now.keys() | off.keys() | R0.keys() | R1.keys() | I0.keys() | I1.keys()
        z=1 if n%2==0 else -1
        for k in keys:
            a,b,c,d=now.get(k,ZERO)
            e,f,g,h=G.get(k,ZERO)
            # Rational part of 8 S² E/i: frequency, (1-2k) S_D U, -U S_D.
            q=8*k[0]*DEN
            actual=(q*a+2*g-2*DEN*b,q*b+2*h-2*DEN*a,
                    q*c+2*e-2*DEN*d,q*d+2*f-2*DEN*c)
            v,u=R0.get(k,0),R1.get(k,0)
            assert actual==(v,z*u,u,z*v),(n,k,"rational matrix mismatch")
            q=8*k[1]*DEN
            e,f,g,h=off.get(k,ZERO)
            v,u=I0.get(k,0),I1.get(k,0)
            assert (q*a+e,q*b+f,q*c+g,q*d+h)==(v,z*u,u,z*v),(n,k,"radical matrix mismatch")
            seen+=4
        last=G
    assert next(stream,None) is None
    return seen


def check_means(U,means):
    """Use det and tr(S_D adj(U) (S_D+q S_R) U)/2 at Fourier mode zero."""
    size=2*len(U)
    determinant=[0]*size
    direct=[0]*size
    shifted=[0]*size
    for i,left in enumerate(U):
        for j,right in enumerate(U):
            if len(left)>len(right):
                continue
            weight=1 if len(left)==len(right) else 2
            n=i+j
            if n%2==0:
                det2,channel=0,0
                for (k,l),(a,b,c,d) in left.items():
                    e,f,g,h=right.get((-k,-l),ZERO)
                    det2+=a*h+d*e-b*g-c*f
                    channel+=a*e+d*h-b*f-c*g
                determinant[n]+=det2*weight
                direct[n]+=channel*weight
            else:
                tilt=0
                for (k,l),(a,b,c,d) in left.items():
                    for m in ((1-k,1-l),(1-k,-1-l),(-1-k,1-l),(-1-k,-1-l)):
                        e,f,g,h=right.get(m,ZERO)
                        tilt-=d*f+b*h-c*e-a*g
                shifted[n+1]+=tilt*weight
    for n in range(size):
        assert (determinant[n],0)==tuple(2*a for a in means[0][n]),(n,"determinant")
        assert (2*direct[n],shifted[n])==tuple(4*a for a in means[1][n]),(n,"channel mean")


def verify(K,channels,info,residue):
    assert info["unit"]==DEN
    U=matrices(channels)
    count=check_residuals(K,U,residue(K,channels))
    check_means(U,info["means"])
    # Half the trace of (S_D + q S_R) U S_D is w + q (b-c)/2.
    for j in range(1,len(U),2):
        s=0
        for p in ((1,1),(1,-1),(-1,1),(-1,-1)):
            a,b,c,d=U[j].get(p,ZERO)
            s+=c-b
        assert s==2*info["numerator"][j+1],(j,"tracking mean")
    assert not any(info["numerator"][1::2]) and info["numerator"][0]==0
    print("Independent integer checks:",count,"matrix entries and three full mean polynomials")
    if len(K)<100:
        def fake():
            for n,j,r,s in residue(K,channels):
                if n==2 and j==1:
                    r[0,0]=r.get((0,0),0)+1
                yield n,j,r,s
        try:
            check_residuals(K,U,fake())
        except AssertionError as err:
            assert "rational matrix mismatch" in str(err),err
        else:
            raise AssertionError("accepted a corrupted low-order residual")
        print("Rejected a one-unit error in degree two")

