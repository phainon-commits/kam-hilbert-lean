"""Exact bootstrap inequalities for the fixed target 1/2. No floating comparisons."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import json
import sys
from verify import verify, MAX_DIGITS, read_bounded
from means import mean_bounds

def require(ok, name):
    if not ok:
        raise ArithmeticError(name)

ROOT2_HI = F(99,70)
L = F(70)
require(ROOT2_HI**2 > 2 and 2+4*ROOT2_HI*32/F(27,10) < L, "inverse budget")
require(F(1, 1)/(1-F(1,16)) < F(11,10), "positive remaining strip")

def check(data):
    x = F(data["radius"])
    n = data["n"]
    require(n%2==0,"even posterior order")
    print(verify(data, expected_radius=x))
    table = data["norm_upper"]["11/10"]
    c,d,r,t = (F(table["U"][name]) for name in ("w_minus_one","u_D","u_R","u_I"))
    defect = sum(map(F,table["residual"].values()))
    W,u = 1+c,d+r+t
    q = 2*ROOT2_HI*x*F(11,10)**2
    det_mean,axis_mean = mean_bounds(data)
    ew,ed,er,et = (F(table["residual"][name]) for name in ("scalar","D","R","I"))
    oscillation = 4*n*(1+ROOT2_HI)*(W*ew+d*ed+r*er+t*et)
    delta = 2*c+c*c+d*d+r*r+t*t
    if n>10:
        delta = min(delta, det_mean+oscillation)
    require(delta < 1, "determinant")
    inv = 1/(1-delta)
    p = 2*(W+u)*inv*defect
    B0 = (1+q)*(1+2*u*(W+u)*inv)
    gap = 1-2*(r*r+t*t+q*(W*t+d*r))*inv
    if n>10 and det_mean+oscillation < 1:
        nonconstant = 2*(r*r+t*t+q*(W*t+d*r))
        gap = max(gap, 1-(axis_mean+nonconstant*oscillation/(1-det_mean-oscillation))/(1-det_mean))
    require(gap > 0, "mean denominator")
    margin = gap/10 if n<=20 else gap/5
    a,B = gap-margin,B0+margin
    M = 1+B/a
    h = 2*M*L*p
    require(0 <= h < 1, "exponential majorant")
    require(B0*h/(1-h) <= margin, "Q variation")
    ratio = M*M*L*p/(2*(1-h))
    require(ratio <= F(1,4), "geometric decay")
    tail = p/((1-ratio)*a)
    require(F(data["kappa_upper"])+tail < F(1,2), "positive real mass")
    if n==10 and x == F(1,10):
        # Real angle estimates. Compare a unit quaternion to 1 on w>0.
        require(c < 1 and (d*d+r*r+t*t) < ((1-c)*F(384,1000))**2, "real normalized frame")
        require(h < F(1,4000), "size of infinite correction")
        require(F(384,1000)+h/2+2*ROOT2_HI*x < F(67,100), "orbit separation")
        require(F(data["kappa_upper"])+tail-F(11,14)*x*x < F(72,10000)*x*x, "quadratic law")
        require(p < F("1.475e-7") and ratio < F("7.35e-4") and tail < F("3.916e-7"), "published budget")
        require(gap > F("0.4188") and B0 < F("4.076") and delta < F("0.16345"), "published gap")
    require(all(F(b)==0 for _,b in data["kappa"]), "irrational mass component")
    return dict(x=x,n=n,c=c,d=d,r=r,t=t,det_mean=det_mean,axis_mean=axis_mean,oscillation=oscillation,
                delta=delta,defect=defect,p=p,B0=B0,gap=gap,a=a,B=B,
                M=M,h=h,ratio=ratio,tail=tail,kappa=F(data["kappa_upper"])+tail)

def integer_grid_string(k, digits):
    s = str(abs(k)).rjust(digits+1,"0")
    return ("-" if k<0 else "")+s[:-digits]+"."+s[-digits:]

def enclose(data, stats, x, digits=28):
    require(0 < x <= stats["x"], "requested argument outside radius")
    a,b = [sum(F(row[i])*x**j for j,row in enumerate(data["kappa"])) for i in (0,1)]
    z = 10**(digits+32)
    lo = F(isqrt(2*z*z),z)
    hi = lo + F(1,z)
    err = stats["tail"]*(x/stats["x"])**(data["n"]+2)
    bounds = a+min(b*lo,b*hi)-err, a+max(b*lo,b*hi)+err
    def fmt(divisor):
        lower,upper = (v*10**digits/divisor for v in bounds)
        return [integer_grid_string(v,digits) for v in (lower//1,-((-upper)//1))]
    return dict(x=str(x),kappa=fmt(F(1)),kappa_over_square=fmt(x*x),tail=str(err))

def main(files):
    require(files, "missing certificates")
    for arg in files:
        path = Path(arg)
        data = read_bounded(path)
        stats = check(data)
        print("VERIFIED",arg, " ".join(f"{k}={float(v):.12g}" for k,v in stats.items()),flush=True)
        sample_points = sorted({F(1,400),F(1,100),F(1,25),F(1,10),F(1,8),F(3,20),stats["x"]})
        samples = [enclose(data,stats,s) for s in sample_points if s<=stats["x"]]
        for row in samples:
            print(row["x"],row["kappa"],row["kappa_over_square"])
        result = {"exact":{k:str(v) for k,v in stats.items()},"intervals":samples,
                  "kernel_input":{k:data[k] for k in ("norm_upper","kappa_upper","kappa","n","radius")}}
        path.with_name("bounds-"+path.name).write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    sys.set_int_max_str_digits(MAX_DIGITS)
    main(sys.argv[1:])

