"""Exact independent substitution into the spin equation.

All coordinates of E divided by i are in Q(sqrt(2)), with common
denominator 56*S^2. The two implementations below use scalar channels
and 2x2 matrices respectively. There is no truncation of the residual.
"""
from hashlib import sha256
from wide import S, WIDTH, validate, bound, row_add, shift, signed_means
from matrix_check import matrices, check_means, ZERO


def stream(a,U):
    N=len(a)-1
    for n in range(2*N+2):
        current=[f[n] if n<=N else {} for f in U]
        prev=[f[n-2] if 2<=n<=N+2 else {} for f in U]
        for j in (2*(n%2),2*(n%2)+1):
            col=(2,3,0,1)[j]
            mixed={}
            for m in range(max(1,n-N+(1-n%2)),min(n+1,N),2):
                row_add(mixed,U[col][n-m],a[m])
            real,irr={},{}
            row_add(irr,shift(mixed),7 if j<2 else -7)
            sign=1 if j in (0,3) else -1
            for k,v in current[j].items():
                real[k]=56*sign*S*k[0]*v
                irr[k]=irr.get(k,0)+56*sign*S*k[1]*v
            if j==2:
                row_add(real,current[3],28*S)
            if j==3:
                row_add(real,current[2],-28*S)
            row_add(real,prev[(1,0,3,2)[j]],(22,-22,-22,22)[j]*S)
            yield n,j,real,irr


def recheck(a,V,source):
    N=len(a)-1
    seen=0
    for n in range(2*N+2):
        U=V[n] if n<=N else {}
        P=V[n-2] if 2<=n<=N+2 else {}
        M={}
        for j in range(1,N,2):
            if not (0<=n-j<=N):
                continue
            t=7*a[j]
            for k,(b,c,d,f) in V[n-j].items():
                g,h,p,q=M.get(k,ZERO)
                M[k]=(g-t*b,h-t*c,p+t*d,q+t*f)
        W={}
        for (k,l),(b,c,d,f) in M.items():
            for x in ((k+1,l+1),(k+1,l-1),(k-1,l+1),(k-1,l-1)):
                g,h,p,q=W.get(x,ZERO)
                W[x]=(g+b,h+c,p+d,q+f)
        i,j,A,B=next(source)
        y,z,C,D=next(source)
        assert (i,j,y,z)==(n,2*(n%2),n,2*(n%2)+1)
        mirror=1-2*(n%2)
        for k in U.keys()|P.keys()|W.keys()|A.keys()|B.keys()|C.keys()|D.keys():
            b,c,d,f=U.get(k,ZERO)
            g,h,p,q=P.get(k,ZERO)
            scalar=56*S*k[0]
            direct=(scalar*b+14*S*(d-c)-22*S*p,
                    scalar*c+14*S*(f-b)-22*S*q,
                    scalar*d+14*S*(b-f)-22*S*g,
                    scalar*f+14*S*(c-d)-22*S*h)
            t,r=A.get(k,0),C.get(k,0)
            assert direct==(t,mirror*r,r,mirror*t),(n,k,'rational')
            g,h,p,q=W.get(k,ZERO)
            scalar=56*S*k[1]
            irr=(scalar*b+g,scalar*c+h,scalar*d+p,scalar*f+q)
            t,r=B.get(k,0),D.get(k,0)
            assert irr==(t,mirror*r,r,mirror*t),(n,k,'irrational')
            seen+=4
    assert next(source,None) is None
    return seen


def extract(a,U):
    N=len(a)-1
    assert a[1]==S and not any(a[0::2]) and all(type(v) is int for v in a)
    dig,count=validate([0]*len(a),U)
    source=sha256((dig+str(a)).encode()).hexdigest()
    M=2*N+2
    weight=[WIDTH.numerator**j*WIDTH.denominator**(M-j) for j in range(M+1)]
    totals=[[0]*M for _ in range(8)]
    for j,col in enumerate(U):
        for n,row in enumerate(col):
            if n:
                totals[j][n]=sum(abs(v)*weight[abs(i)+abs(l)] for (i,l),v in row.items())
    residue=sha256()
    entries=low=0
    for n,j,A,B in stream(a,U):
        for k in sorted(A.keys()|B.keys()):
            v,w=A.get(k,0),B.get(k,0)
            if not (v or w):
                continue
            assert n%2==j//2==k[0]%2==k[1]%2
            assert max(map(abs,k))<=min(n,N+1)
            t=-k[0],-k[1]
            s=-1 if j in (0,3) else 1
            assert A.get(t,0)==s*v and B.get(t,0)==s*w
            residue.update(f'{n} {j} {k} {v} {w}\n'.encode())
            entries+=1
            low+=int(n<=N)
            totals[j+4][n]+=bound(v,w)*weight[abs(k[0])+abs(k[1])]
    assert all(row[0]==0 for row in totals)
    data=[(row,(S if j<4 else 56*S*S)*WIDTH.denominator**M)
          for j,row in enumerate(totals)]
    means=signed_means(U)
    V=matrices(U)
    check_means(V,means)
    checks=recheck(a,V,stream(a,U))
    if N<=80:
        def bad():
            for n,j,A,B in stream(a,U):
                if n==1 and j==2:
                    B[1,1]=B.get((1,1),0)-1
                yield n,j,A,B
        try:
            recheck(a,V,bad())
        except AssertionError as error:
            assert error.args[0][-1]=='irrational'
        else:
            raise AssertionError("missed a one-unit error")
        print("Detected a one-unit error in the leading radical coefficient")
    # If H is the polynomial below divided by S^2, the approximate mean
    # response numerator after division by u equals H/sqrt(2).
    D,R=means
    assert all(y==0 for _,y in R[:2]) and all(y==0 for _,y in D)
    H=[-y for _,y in R[2:]]
    assert H[0]<0 and not any(H[1::2])
    print("Fold digest",source,residue.hexdigest(),[count,entries,low,checks],flush=True)
    return dict(n=N,unit=S,width=str(WIDTH),a=a,counts=[count,entries,low,checks],
                source=source,residual=residue.hexdigest(),data=data,D=D,H=H)

