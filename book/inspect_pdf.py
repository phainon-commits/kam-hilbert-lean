"""Inspect the artifact and save selected previews on the same runner."""
from pathlib import Path
import subprocess as sp
import re, unicodedata, hashlib, json, os

pdf = Path("KAM-Return-v41.pdf")
tex=pdf.with_suffix(".tex").read_text().splitlines()
log=pdf.with_suffix(".log").read_text(errors="replace")
pages=sp.check_output(["pdftotext","-layout",str(pdf),"-"]).decode().split("\f")
if not pages[-1].strip():
    pages.pop()
pages=[unicodedata.normalize("NFKC",p) for p in pages]
text="".join("".join(pages).split())
required=["无穷维","同一个质量","反函数","Hamilton","非零","补概率","对数角权","0.82567206521765477783613","0.3031893729272944","双频质量","严格为正","布鲁诺","正规质量闭包","绕行换框","全壳同胚","纯奇异连续","质量响应","分层约化定理","临界谱隙阶","截断定理","半阶能量","裸环面","非线性稳定时间","重排非共振窗","慢相位","两种局部维数","双无界谱定理","原坐标抽样","同组补偿","双列全维定理","任意幂次稳定定理","分数域中的物理解","定量稳定定理","权次数","近似作用量在物理轨道","物理展平到定量","修正作用量的误差","原坐标扭转定理","二元扭转的收敛平均","每个活动位置只计一次","块扭转下的全维几何","原坐标扭转后的整图迭代","原位置扭转下的物理初值抽样","临界相邻混合与跨块非线性","原位置扭转与两列之间的相位反馈","临界耦合整链上的全维","线性谱与局部小除数","局部角长度与布鲁诺积分","中点变换与逐位置","不同半径上的解析变换","连通链上的固定频率整图","连通链中原坐标的抽样与动力学","每条边都达到临界阶的两类链","平方谱与固定临界耦合的全维定理","裸平方谱连通链的一次四次正规化","标记直径的计数与相对","速度范数与带权转置","从四次正规化到相对速度界","标记直径下的截断","归一化整图到平方谱原方程","非线性弹簧的全维环面","位移弹簧链的谱","单振子的精确作用量","位移链的三次与四次中点消去","振幅与耦合强度的共同估计","位移链的初值与真运动","三次勾股共振的统一分离","振幅一致定理","原物理距离下任意多项式时间","两种连通链的尾谱渐近","尾链的有限阶正规形","图旁的正则坐标与两份作用量权","低位置的有限Hamilton","前段的控制与可移动截点","尾段的径差与物理空间中的延续","快速递增权与远处","两条固定链的显式稳定时间","随阶数增长的尾谱除数","随稳定时间增长的尾部正规阶数","消去的随阶界","显式时间区间上的两段合并","真变分、放大方向与有限维体积","真实变分的常剪切与适配度量","变分的线性增长与扩张方向计数","体积放大的主项与维数分布","位移链物理度量中的迹类余项","近邻缺陷的对数部分和","例外时刻与原度量的体积发散","时间与体积阶数的共同极限"]
issues=[w for w in required if w not in text]
previews=Path("pages")
previews.mkdir(exist_ok=True)
aux = pdf.with_suffix(".aux").read_text()
numbers = [int(m[1]) for m in re.finditer(r"^\\ProofChapter\{chap([0-9]+)\}", "\n".join(tex), re.M)]
contents = [int(m[1]) for m in re.finditer(r"^\\ContentsLine\{chap([0-9]+)\}", "\n".join(tex), re.M)]
references = [(int(m[1]),int(m[2])) for m in re.finditer(
    r"\\newlabel\{pg:chap(\d+)\}\{\{[^{}]*\}\{(\d+)\}",aux)]
starts = [n for _,n in references]
index_ok = (numbers == contents == [c for c,_ in references] == list(range(1,len(numbers)+1))
            and len(numbers) >= 148 and len(set(starts)) == len(starts)
            and starts == sorted(starts) and 1 < starts[0] <= starts[-1] <= len(pages))
print("Chapter references", len(numbers), len(contents), len(starts), index_ok)
samples=set(range(1,starts[0] if index_ok else 20))|{len(pages),len(pages)//2}
for s in ("高阶时收紧","双频质量漂移的精确","漂移级数每一阶","双横轴波形","布鲁诺半径","有符号平均和轴","无限作用量整图","自动约化。不预先","模型和适用条件","任意固定扰动下","把高模余项单独传递","折点的消失阶","整数绕行是否用尽","平方之后总有","两个质量之间有缺口","什么样的闭集","大质量端的统一","同一波形上的纯","谱投影和尾部","标量线性步和实平均","临界阶归约定理","行平方和为什么","原始Bruno积分","无穷作用量的截断","模型和适用域","接近对数的谱隙","两种联合参数尺度","无界法向算子","同相点实现","物理邻域内的修正","偏离零截面","跟踪相位与","切向变分的常量","角模计数的精确","每个角模只用","慢相位对可测","纯奇异连续谱的","尺度之间的空隙","谱测度的两种局部","切向与法向同时","能量稳定时间","两列振子同时","精确辛变换","原坐标抽样","两坐标矩形","备用坐标","无穷多远距离","任意幂次的稳定时间","薄域中的有限阶","从有限坐标变分","分数域中的物理解","从任意幂次到显式","正向递推的有序树","近似作用量在物理轨道","物理展平到定量","修正作用量的误差","原坐标扭转定理","二元扭转的收敛平均","每个活动位置只计一次","块扭转下的全维几何","原坐标扭转后的整图迭代","原位置扭转下的物理初值抽样","临界相邻混合与跨块非线性","原位置扭转与两列之间的相位反馈","临界耦合整链上的全维","线性谱与局部小除数","局部角长度与布鲁诺积分","中点变换与逐位置","不同半径上的解析变换","连通链上的固定频率整图","连通链中原坐标的抽样与动力学","每条边都达到临界阶的两类链","平方谱与固定临界耦合的全维定理","裸平方谱连通链的一次四次正规化","标记直径的计数与相对","速度范数与带权转置","从四次正规化到相对速度界","标记直径下的截断","归一化整图到平方谱原方程","非线性弹簧的全维环面","位移弹簧链的谱","单振子的精确作用量","位移链的三次与四次中点消去","振幅与耦合强度的共同估计","位移链的初值与真运动","三次勾股共振的统一分离","振幅一致定理","原物理距离下任意多项式时间","两种连通链的尾谱渐近","尾链的有限阶正规形","图旁的正则坐标与两份作用量权","低位置的有限Hamilton","前段的控制与可移动截点","尾段的径差与物理空间中的延续","快速递增权与远处","两条固定链的显式稳定时间","随阶数增长的尾谱除数","随稳定时间增长的尾部正规阶数","消去的随阶界","显式时间区间上的两段合并","真变分、放大方向与有限维体积","真实变分的常剪切与适配度量","变分的线性增长与扩张方向计数","体积放大的主项与维数分布","位移链物理度量中的迹类余项","近邻缺陷的对数部分和","例外时刻与原度量的体积发散","时间与体积阶数的共同极限"):
    for j,p in enumerate(pages,1):
        if index_ok and j<starts[0]: continue
        if s in "".join(p.split()):
            samples.add(j)
            break
for j in sorted(samples):
    sp.run(["pdftoppm","-f",str(j),"-l",str(j),"-scale-to","1170","-singlefile",
            "-png",str(pdf),str(previews/f"p{j:03}")],check=True)
boxes=[(float(w),int(i),int(j)) for w,i,j in re.findall(
    r"Overfull \\hbox \(([\d.]+)pt too wide\).*?at lines (\d+)--(\d+)",log)]
for w,i,j in sorted(boxes,reverse=True)[:35]:
    print("Wide line",round(w,1),i,j,tex[i-1][:130])
missing=[s for s in log.splitlines() if "Missing character:" in s]
vertical=[s for s in log.splitlines() if "Overfull \\vbox" in s]
scaled=[(int(i),round(float(w)/float(m),3)) for i,w,m in re.findall(
    r"SCALED FORMULA (\d+) width ([\d.]+)pt max ([\d.]+)pt",log)]
for i,q in sorted(scaled,key=lambda a:-a[1])[:36]:
    print("Display",q,i,tex[i-2][:130])
blank=[j for j,p in enumerate(pages,1) if len(p.strip())<40]
sparse=[(j,len(p.strip())) for j,p in enumerate(pages,1) if len(p.strip())<250]
report=dict(commit=os.environ.get("GITHUB_SHA"),sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),
            pages=len(pages),chapters=len(numbers),index_ok=index_ok,chapter_pages=starts,required_missing=issues,blank=blank,sparse=sparse,
            missing_glyphs=missing,vertical=vertical,overfull=boxes,scaled=scaled,
            unresolved="undefined references" in log)
Path("inspection.json").write_text(json.dumps(report,indent=2,ensure_ascii=False))
print("Text",issues,"short pages",sparse,"glyphs",missing[:8],"vertical",vertical[:6])
print("Overfull boxes",len(boxes),"display reductions",len(scaled))
assert index_ok and len(pages)>25 and not issues and not blank and not missing and not report["unresolved"]
assert not vertical and not boxes and not scaled

