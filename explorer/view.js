const $=id=>document.getElementById(id), e=massEnclosure(SERIES_DATA);
const sha=SERIES_DATA.commit;
$("source").href="https://github.com/phainon-commits/kam-hilbert-lean/blob/"+sha+"/notes/critical.md";
$("version").textContent="KAM 41  ·  "+sha.slice(0,12);
const plot=$("plot"),fmt=e.fmt, number=a=>Number(a)/1e24;
const mean=pair=>(pair[0]+pair[1])/2n;
let zoom=true, result=null;
const cc=SERIES_DATA.B.map(t=>Number(t)/Number(SERIES_DATA.D));
function point(u){
  let x=0;
  for(let i=cc.length-1;i>=0;--i) x=x*u*u+cc[i];
  return [u-u**3*x,(.5-11/14*u*u)/Math.SQRT2];
}
function draw(){
  const x0=zoom?.28:0, y0=zoom?.258:.25,y1=zoom?.305:.36;
  const left=82,right=644,top=48,bottom=309;
  const X=x=>left+(right-left)*(x-x0)/(.31-x0);
  const Y=y=>bottom-(bottom-top)*(y-y0)/(y1-y0);
  const mark=number(result.x),green="#00695e",brown="#a44719",navy="#102e3a";
  const label=(x,y,s,anchor="middle",cl="")=>`<text class="${cl}" x="${x}" y="${y}" text-anchor="${anchor}">${s}</text>`;
  let g=`<title>${$('status').textContent}。横轴为扰动强度，纵轴为物理质量。</title>
    <defs><clipPath id="area"><rect x="82" y="43" width="562" height="271"/></clipPath></defs>
    <rect x="82" y="48" width="562" height="261" fill="#f1f7f4"/>`;
  const narrow=window.innerWidth<551;
  const ticksX=zoom?(narrow?[.28,.29,.3,.31]:[.28,.285,.29,.295,.3,.305,.31]):
    (narrow?[0,.1,.2,.3]:[0,.05,.1,.15,.2,.25,.3]);
  const ticksY=zoom?[.26,.27,.28,.29,.30]:[.26,.28,.30,.32,.34,.36];
  for(const x of ticksX){
    g+=`<path stroke="#d6e2dc" d="M${X(x)} 48V309"/>`+label(X(x),338,x.toFixed(zoom&&!narrow?3:2));
  }
  for(const y of ticksY){
    g+=`<path stroke="#d6e2dc" d="M82 ${Y(y)}H644"/>`+label(69,Y(y)+6,y.toFixed(2),"end");
  }

  g+=label(82,26,"质量 m","start","label")+label(644,373,"扰动强度 |ε|","end","label");
  g+='<path d="M82 48V309H644" stroke="#7e9696" fill="none"/>';
  const s=number(e.s);
  const line=(start,end,color)=>{
    let d="";
    for(let i=0;i<=800;i++){
      const [x,y]=point(start+(end-start)*i/800);
      d+=(i?"L":"M")+X(x).toFixed(2)+" "+Y(y).toFixed(2);
    }
    return `<path d="${d}" stroke="${color}" fill="none" stroke-width="4.2" stroke-linecap="round"/>`;
  };
  g+='<g clip-path="url(#area)">'+line(0,s,green)+line(s,.405,brown)+'</g>';
  const [px,py]=point(s), dots=[];
  g+=`<path stroke="#566f75" stroke-width="2" stroke-dasharray="6,5" d="M${X(mark)} 48V309"/>
    <circle cx="${X(px)}" cy="${Y(py)}" r="7" fill="#fec175" stroke="${navy}" stroke-width="2"/>`;
  for(const [a,c] of [[result.left,green],[result.right,brown]]) {
    if(!a) continue;
    const y=number(mean(a.m));
    dots.push([X(mark),Y(y),c]);
  }
  for(const [x,y,c] of dots) g+=`<circle class="match" cx="${x}" cy="${y}" r="7.5" fill="${c}" stroke="#fff" stroke-width="2.7"/>`;
  plot.innerHTML=g;
  $("full").setAttribute("aria-pressed",String(!zoom));
  $("close").setAttribute("aria-pressed",String(zoom));
  $("close").disabled=mark<.28;
  $("close").title=mark<.28?"扰动强度达到 0.28 后可放大":"放大折点附近";
}
function entry(v,title,lower){
  const [a,b]=v.m;
  let approx=fmt(mean(v.m),9);
  return `<div class="result ${lower?'lower':''}"><div class="tag">${title}</div>
    <div class="mass">m ≈ ${approx}</div>
    <dl><dt>质量下界</dt><dd>${fmt(a,14)}</dd><dt>质量上界</dt><dd>${fmt(b,14,true)}</dd>
    <dt>参数 u 约为</dt><dd>${fmt(mean(v.u),9)}</dd></dl></div>`;
}
function present(){
  const {kind,left,right,gap}=result;
  document.body.dataset.state=kind;
  let html=left?entry(left,"原点支",false):"";
  let title,note;
  if(kind==="single"){
    title="曲线上有一个交点";
    note="虚线只与原点支相交。折返支的扰动强度有正下界，约为 0.29032。";
  } else if(kind==="double"){
    title="曲线上有两个交点";
    html+=entry(right,"折返支",true);
    const low=gap>0n?fmt(gap,12):"0";
    note=low!=="0" && Number(low)>0 ? `两壳质量至少相差 <b>${low}</b>。两支各有一个解，质量较小的是折返支。` :
      "两支各有一个解。当前外包区间太宽，未给出质量差的正数下界。";
  } else if(kind==="above"){
    title="这段曲线上没有交点";
    html="<p>给定强度已超过折点的严格上界。试把数值调回 0.30，查看两支如何分开。</p>";
    note="这不排除其他绕行质量。结论限于这条曲线的已证参数段。它无法排除其他参数段或更远处的解。";
  } else if(kind==="peak"){
    title="落在折点外包内";
    html=entry(e.peak,"折点本身的质量",false);
    note="输入与临界强度的大小关系尚不确定，因此暂不报交点个数。精确等于临界值时两支合一。";
  } else {
    title="折返支端点待定";
    note="原点支有一个解。输入与折返支末端的外包重叠，无法判定第二个解是否仍在已证参数段。";
  }
  $("values").innerHTML=html;
  $("status").textContent=title;
  $("resultNote").innerHTML=note;
  draw();
}

function choose(s,auto=false){
  const x=e.read(s),input=$("x"),warn=$("feedback");
  input.value=s;
  warn.hidden=x!==null;
  input.setAttribute("aria-invalid",String(x===null));
  if(x===null){
    warn.textContent="请用 0 至 0.31 的十进制数，最多 22 位小数。图和结果保留上次有效值。";
    input.focus();
    return;
  }
  warn.textContent="";
  if(x<28n*e.one/100n) zoom=false;
  else if(auto) zoom=true;
  result=e.evaluate(x);
  $("chosen").textContent="|ε| = "+s;
  $("slider").value=String((x+5n*10n**18n)/(10n**19n));
  present();
}
for (const b of document.querySelectorAll("[data-x]"))
  b.addEventListener("click",()=>choose(b.dataset.x,true));
$("slider").addEventListener("input",ev=>choose((Number(ev.target.value)/100000).toFixed(5)));
$("x").addEventListener("keydown",ev=>{if(ev.key==="Enter") choose(ev.target.value,true)});
$("enter").addEventListener("click",()=>choose($("x").value,true));
$("full").addEventListener("click",()=>{zoom=false;draw()});
$("close").addEventListener("click",()=>{if(result.x>=28n*e.one/100n){zoom=true;draw()}});
window.addEventListener("resize",draw);
choose("0.30",true);


const repoURL="https://github.com/phainon-commits/kam-hilbert-lean/blob/"+sha+"/notes/";
$("windProof").href=repoURL+"winding.md";
$("denseProof").href=repoURL+"global-mass.md";
function showWinding(){
  const n=Number($("winding").value),{a,b,base,value,same}=e.winding(n);
  const mark=s=>"0."+s.slice(0,same)+"<b>"+s.slice(same,same+1)+"</b>"+s.slice(same+1);
  $("windN").value=n;
  $("shared").textContent=same?"前 "+same+" 位小数相同":"小数首位已不同";
  $("limitMass").innerHTML=mark(base);
  $("newMass").innerHTML=mark(value);
  $("windPair").textContent="k = ("+a+", −"+b+")";
}
$("winding").addEventListener("input",showWinding);
showWinding();
