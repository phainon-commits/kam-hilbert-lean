/* An outward-rounded evaluator. Coordinates used to draw the SVG are separate. */
"use strict";
function massEnclosure(data) {
  const one=10n**24n, ten=10n, zero=0n;
  const den=BigInt(data.D), nums=data.B.map(BigInt);
  const samples=data.bounds.map(([u,t])=>[BigInt(u),BigInt(t)]);
  const s=BigInt(data.s), L=BigInt(data.low), H=BigInt(data.high);
  const R=405n*one/1000n, root=BigInt(data.sqrtFloor), r0=BigInt(data.u0), r1=BigInt(data.u1);
  if (!(root*root<=2n*one*one && (root+1n)**2n>2n*one*one)) throw Error('平方根外包异常');
  const up=(a,b)=>(a+b-1n)/b;
  function read(str) {
    let t=String(str).trim();
    if (!/^(?:0|0?\.[0-9]{1,22})$/.test(t)) return null;
    const f=t.split('.')[1]||'';
    let k=BigInt(f.padEnd(24,'0'));
    return k<=31n*one/100n ? k : null;
  }
  function fmt(k,places=12,ceil=false) {
    if(k<0n) throw Error("负值超出显示范围");
    const z=ten**BigInt(24-places),p=ceil?up(k,z):k/z;
    if (!places) return p.toString();
    const digits=p.toString().padStart(places+1,'0');
    return digits.slice(0,-places)+'.'+digits.slice(-places);
  }
  function value(u) {
    if(u<0n || u>R) throw Error("参数超出已认证区间");
    if(u===0n) return [zero,zero];
    const q=u*u,w=one*one;
    let l=0n,h=0n;
    for(let i=nums.length-1;i>=0;--i) {
      l=nums[i]+l*q/w;
      h=nums[i]+up(h*q,w);
    }
    let err=null;
    for(const [y,t] of samples) if(y>=u){
      // The analytic remainder starts in degree three.
      const b=up(t*u*q,y*y*y);
      if(err===null || b<err) err=b;
    }
    if(err===null) throw Error("缺少覆盖当前参数的收敛圆盘");
    return [u-up(u*q*h,den*w)-err,u-u*q*l/(den*w)+err];
  }
  function mass(u) {
    const t=7n*one*one-11n*u*u;
    return [t/(14n*(root+1n)),up(t,14n*root)];
  }
  function summarize(a,b) {
    return {u:[a,b],m:[mass(b)[0],mass(a)[1]],
            k:[11n*a*a/(14n*one),up(11n*b*b,14n*one)]};
  }
  function solve(x,a,b,increasing) {
    const side=u=>{
      const [lo,hi]=value(u), sign=x>hi ? -1 : x<lo ? 1 : 0;
      return increasing?sign:-sign;
    };
    if (increasing ? side(a)!==-1 : side(b)!==1) throw Error("端点与单调区间不一致");
    for (let i=0;i<78 && b-a>8n;i++) {
      let advanced=false;
      for (let u of [(a+b)/2n,(3n*a+b)/4n,(a+3n*b)/4n]) {
        if(increasing ? u>r0 : u<r1) continue;
        const sign=side(u);
        if (sign===0) continue;
        if (sign<0) a=u; else b=u;
        advanced=true;
        break;
      }
      if(!advanced) break;
    }
    return summarize(a,b);
  }
  const endpoint=value(R),peak=summarize(r0,r1);
  function evaluate(x) {
    if(x===null || x<0n || x>31n*one/100n) throw Error("请填写 0 到 0.31 的十进制数");
    if(x>H) return {kind:"above",x};
    if(x>=L) return {kind:"peak",x,peak};
    if(x===0n) return {kind:"single",x,left:summarize(zero,zero)};
    // The certificate guarantees a unique root on each indicated monotone side.
    // A wider enclosure is retained if the point predicate at an endpoint ties.
    const left=solve(x,0n,r1,true);
    if(x<endpoint[0]) return {kind:"single",x,left};
    if(x<=endpoint[1]) return {kind:"edge",x,left};
    const right=solve(x,r0,R,false);
    return {kind:"double",x,left,right,gap:left.m[0]-right.m[1]};
  }
  // Independent example at zero perturbation. Compare the first 42 certified
  // decimals without subtracting nearby irrational numbers in floating point.
  const scale=10n**100n, sq=2n*scale*scale;
  let radical=2n*scale, next=(radical+sq/radical)/2n;
  while(next<radical){radical=next;next=(radical+sq/radical)/2n}
  if(radical*radical>sq || (radical+1n)**2n<=sq) throw Error("根号 2 的整数界未闭合");
  function winding(n){
    if(!Number.isInteger(n) || n<0 || n>23) throw RangeError("序号超出演示范围");
    let a=1n,b=0n;
    for(let i=0;i<=n;i++) [a,b]=[17n*a+24n*b,12n*a+17n*b];
    if(a*a-2n*b*b!==1n) throw Error("绕行恒等式异常");
    const ref=[scale*scale/(2n*(radical+1n)),up(scale*scale,2n*radical)];
    const sep=[scale*radical/(a*scale+b*radical),
      up(scale*(radical+1n),a*scale+b*(radical+1n))];
    const mass=ref.map((v,i)=>v+sep[i]);
    const prefix=pair=>{
      const lo=pair[0]/10n**58n,hi=pair[1]/10n**58n;
      if(lo!==hi) throw Error("小数前缀待定");
      return lo.toString().padStart(42,"0");
    };
    const base=prefix(ref),value=prefix(mass);
    let same=0;
    while(same<42 && value[same]===base[same]) ++same;
    return {a,b,base,value,same,mass,sep,scale,radical};
  }
  return {winding,one,fmt,read,value,mass,evaluate,endpoint,peak,R,L,H,s,r0,r1};
}
if(typeof module!=="undefined") module.exports=massEnclosure;

