"use strict";
const assert=require("node:assert/strict"),data=require("./data.json");
const build=require("./engine.js"),e=build(data);
const shape=require("../geometry/reference/geometry-160.json");
function convert(s){
  const [a,b=""]=s.split(".");
  return BigInt(a)*e.one+BigInt(b.padEnd(24,"0"));
}
function overlaps(pair,refs){
  const [a,b]=refs.map(convert);
  assert(pair[0]<=pair[1] && b>=a && pair[1]>=a && pair[0]<=b,
    [pair,refs].join(" against "));
}
const at=s=>e.evaluate(e.read(s));
for (const s of ["","-0.2","NaN","e"," . ","3e-1","+0.2","0.3101","０.３", "0.30000000000000000000000","...","0.2\n0"]){
  assert.equal(e.read(s),null);
  assert.throws(()=>at(s));
}
assert.throws(()=>e.value(-1n));
assert.throws(()=>e.value(e.R+1n));
assert.throws(()=>build({...data,sqrtFloor:(BigInt(data.sqrtFloor)+1n).toString()}));
assert.equal(e.fmt(1n,10,true),"0.0000000001");
assert.equal(e.fmt(1n,10,false),"0.0000000000");
assert.deepEqual(at("0").left.u,[0n,0n]);
assert.equal(e.read(".3"),e.read("0.30"));
for (const [state,values] of Object.entries({
  single:["0","0.0000000000000000000001","0.04","0.20","0.28","0.29","0.29032"],
  double:["0.29033","0.295","0.30","0.302","0.303","0.30318","0.3031893729272944"],
  edge:["0.29032085"],peak:["0.3031893729272946"],above:["0.3031893729272950","0.305","0.31"]
})){
  for (const s of values) assert.equal(at(s).kind,state,s);
}
for(const x of e.endpoint) assert.equal(e.evaluate(x).kind,"edge");
for(const x of [e.L,e.H]) assert.equal(e.evaluate(x).kind,"peak");
assert.equal(e.evaluate(e.endpoint[0]-1n).kind,"single");
assert.equal(e.evaluate(e.endpoint[1]+1n).kind,"double");
assert.equal(e.evaluate(e.L-1n).kind,"double");
assert.equal(e.evaluate(e.H+1n).kind,"above");
overlaps(e.endpoint,shape.x_at_radius);
overlaps(e.peak.m,shape.fold.mass);
for(const [x,refs] of Object.entries(shape.double)){
  const [p,q]=x.split("/").map(BigInt);
  const r=e.evaluate(e.one*p/q);
  assert.equal(r.kind,"double");
  for(let j=0;j<2;++j){
    const v=[r.left,r.right][j];
    for(const [k,n] of [["m","mass"],["k","kappa"],["u","u"]]) overlaps(v[k],refs[j][n]);
  }
}
const r=at("0.30");
assert(r.left.m[0]>convert("0.28615099531759") && r.left.m[1]<convert("0.28615099531760"));
assert(r.right.m[0]>convert("0.26974581272") && r.right.m[1]<convert("0.26974581274"));
assert(r.gap>convert("0.0164"));
console.log("Eight roots cross-checked against exact rational enclosures. Invalid inputs, boundaries, square root checked.");
const count={single:0,edge:0,double:0,peak:0,above:0};
let a=-1n,b=e.one;
for(let i=0n;i<=31000n;i++){
  const x=i*10n**19n,r=e.evaluate(x);
  count[r.kind]++;
  if(r.kind==="above"){ assert(x>e.H);continue; }
  assert(r.left.u[0]>a && r.left.m[0]>0n && r.left.m[0]<=r.left.m[1]);
  a=r.left.u[1];
  if(i>0n){
    assert(e.value(r.left.u[0])[1]<x && e.value(r.left.u[1])[0]>x);
  }
  if(r.kind==="double"){
    assert(r.right.u[1]<b && r.right.m[0]>0n && r.right.m[0]<=r.right.m[1]);
    assert(e.value(r.right.u[0])[0]>x && e.value(r.right.u[1])[1]<x);
    assert(r.gap>0n);
    b=r.right.u[0];
  }
}
assert.deepEqual(count,{single:29033,edge:0,double:1286,peak:0,above:682});
console.log("All 31,001 slider positions checked",count);

let previous=null;
for(let n=0;n<=23;n++){
  const result=e.winding(n);
  const {a,b,same,value,base,mass,sep,radical:r,scale:S}=result;
  assert(a*a-2n*b*b===1n);
  assert(sep[0]>0n && sep[1]>=sep[0] && mass[0]<=mass[1]);
  assert.equal(value.length,42);
  assert(same<42 && base.slice(0,same)===value.slice(0,same) && base[same]<value[same]);
  // Independent expression (a+1/4)*sqrt(2) - 2b. Use extra digits for cancellation.
  const left=(4n*a+1n)*r-8n*b*S,right=(4n*a+1n)*(r+1n)-8n*b*S;
  assert(left<4n*mass[1] && right>4n*mass[0]);
  assert.equal(left/(4n*10n**58n),BigInt(value));
  assert.equal(right/(4n*10n**58n),BigInt(value));
  if(previous) assert(previous.mass[0]>mass[1] && previous.sep[0]>sep[1]);
  previous=result;
}
assert.equal(e.winding(0).a,17n);
assert.equal(e.winding(0).b,12n);
for(const n of [-1,0.5,24,Infinity,NaN,"0"]) assert.throws(()=>e.winding(n));
console.log("24 winding labels, Pell identities and 42-digit decimal prefixes independently checked.");
