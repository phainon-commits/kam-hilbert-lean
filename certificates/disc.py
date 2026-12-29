"""Strict rational tests of the larger disc, the inverse branch, and orbit separation."""
import json
from fractions import Fraction as F
from pathlib import Path
from posterior import ROOT2_HI, require

def verify_numbers(report):
    R = {k:F(x) for k,x in report["exact"].items()}
    meta = report["kernel_input"]
    X,N = R["x"],int(R["n"])
    require(X==F(1,5) and N==28, "degree or radius")
    S=X*X
    coefs=[F(a) for a,b in meta["kappa"]]
    require(all(F(b)==0 for a,b in meta["kappa"]) and all(v==0 for v in coefs[1::2]),"rational even polynomial")
    require(coefs[0]==0 and coefs[2]==F(11,14) and coefs[4]==F(3537,5488)
            and all(v>0 for v in coefs[2::2]),"positive polynomial")
    K=F(meta["kappa_upper"])
    require(R["delta"]<F(".222") and R["defect"]<F("1.496e-8")
            and R["h"]<F(".000364") and R["tail"]<F("1.8e-7"), "base disc")
    require(K+R["tail"]<F(".033028") and
            coefs[4]-R["tail"]/S**2>F(".644"),"real drift")
    # Use the exact same finite polynomials, enlarged by degree only.
    j=F(201,200)
    Y=j*X
    SY=Y*Y
    c,d,r,t = (R[l]*j**N for l in ("c","d","r","t"))
    W,u=1+c,d+r+t
    q=2*ROOT2_HI*Y*F(11,10)**2
    p_res=R["defect"]*j**(2*N+1)
    # det-mean and its oscillatory part have degree at most 2N.
    dm=R["det_mean"]*j**(2*N)
    osc=R["oscillation"]*j**(2*N)
    am=R["axis_mean"]*j**(2*N+1)
    require(dm+osc < 1, "larger determinant")
    inv=1/(1-dm-osc)
    gap=1-(am+2*(r*r+t*t+q*(W*t+d*r))*osc*inv)/(1-dm)
    require(gap>0, "larger frequency derivative")
    p=2*(W+u)*inv*p_res
    B0=(1+q)*(1+2*u*(W+u)*inv)
    margin=gap/5
    B,a=B0+margin,gap-margin
    M=1+B/a
    H=2*M*70*p
    require(H<1 and B0*H/(1-H)<=margin, "larger Q variation")
    ratio=M*M*70*p/(2*(1-H))
    require(ratio <= F(1,4), "larger disc contraction")
    tail=p/((1-ratio)*a)
    require(tail<F("1e-6") and K*j**N+tail<F(1,2), "larger disc tail")
    # Parameter z=x^2, |z|<=S. Absolute coefficient control at SY>S.
    nonlinear=sum(l*coefs[2*l]*S**(l-1) for l in range(2,15))
    derivative=nonlinear+tail/(SY-S)
    require(derivative<F(1,5), "holomorphic derivative")
    require(coefs[4]-tail/(SY*(SY-S))>F(".58"), "strict increase of drift ratio")
    require(2*coefs[2]*S-(K+R["tail"])>F(".0298"), "image disc")
    # Mean correlation with the matched auxiliary solution. Time averages
    # only involve trigonometric polynomials and a uniform error.
    require(1-R["c"]-2*ROOT2_HI*X*R["t"]>0,"numerator sign")
    require(2*(coefs[2]-2*R["defect"]/S)>F("1.49"),"signed average")
    a1,b1=F("1.49"),F("5.55")
    require(2*a1-b1+a1*b1*S<0 and 1+b1*S<F("1.106")**2,"monotone envelope")
    require(1+8*S<F("1.15")**2 and (1+a1*S)/F("1.106")-F("1.15")*R["h"]/2>F(".957"),
            "averaged overlap")
    z=F(8,9)
    require(1-2*z*F(".957")+z*z*(1+2*S)<F(".39")**2 and 2-2*F(".39")>F("1.1")**2,
            "mismatch separation")
    return dict(X=Y,c=c,d=d,r=r,t=t,delta=dm+osc,gap=gap,p=p,B0=B0,H=H,ratio=ratio,tail=tail,
                derivative_error=derivative,image_lower=2*coefs[2]*S-K-R["tail"])

if __name__=="__main__":
    data=json.loads(Path("bounds-order28-r1_5.json").read_text())
    result=verify_numbers(data)
    print("DISC PASS", " ".join(f"{k}={float(v):.13g}" for k,v in result.items()))
    Path("bounds-disc.json").write_text(json.dumps({k:str(v) for k,v in result.items()},indent=2)+"\n")

