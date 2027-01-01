"""Turn Markdown proofs into one Chinese XeLaTeX volume."""
from pathlib import Path
import os, re, math
from chart import chart

here = Path(__file__).resolve().parent
source = here.parent / "notes"
os.chdir(here)
sha = os.environ.get("GITHUB_SHA","local")
repo = "https://github.com/phainon-commits/kam-hilbert-lean"
parts = [
    ("01", "从原方程到流", [
        "01-matrix-reduction", "04-iteration-bounds", "02-flow-and-tori", "03-nonlinear-lift"]),
    ("02", "保持频隙的代价", [
        "single-exponential", "posterior", "high-order", "rigidity"]),
    ("03", "剩下多少质量", [
        "three-rotations", "leading-gap", "global-gap", "frequency"]),
    ("04", "非平衡壳和空间耦合", [
        "spin", "linear-reducibility", "hamilton-and-boundaries", "spin-example"]),
    ("05", "可数个非线性作用量", [
        "infinite", "product-measure", "stretched-exponential", "logarithmic-kam"]),
    ("06", "无界跨谱耦合", [
        "half-order-reducibility", "flows-and-examples", "toeplitz"]),
    ("07", "自治反馈与临界角权", ["autonomous", "bruno"]),
    ("08", "双频质量的临界点", [
        "wide", "disc-checks", "fold", "critical", "positive", "edge", "stable", "branch-tori"]),
    ("09", "整数绕行与质量集合", ["winding", "winding-approx", "winding-density", "winding-fold"]),
    ("10", "全壳频隙分类与物理补测度", [
        "label-secants", "label-measure", "label-limits", "label-classes"]),
    ("11", "共振分层与可数稠密性", [
        "strata-step", "strata-order", "strata-size", "dense-targets",
        "local-mass", "large-mass", "global-mass"]),
    ("12", "谱测度与例外质量", [
        "shell-analytic", "spectral-cover", "physical-gauge", "singular-cantor", "finite-bases"]),
    ("13", "临界阶无界算子", [
        "endpoint", "endpoint-block", "endpoint-kam", "endpoint-flow", "endpoint-sharp"]),
    ("14", "角截断与补概率下界", ["truncation", "sharp-action"]),
    ("15", "自治系统的法向归约", ["autonomous-domain", "autonomous-normal"]),
    ("16", "离开环面后的稳定时间", [
        "physical-flatten", "radial-jet", "normal-connection", "feedback-stability", "tangent-linear"]),
    ("17", "角模计数与裸逆下界", ["entropy", "rank-windows"]),
    ("18", "慢相位和谱测度的维数", [
        "slow-phases", "digit-spectrum", "digit-dimension", "digit-local"]),
    ("19", "两列无界谱的反馈流", [
        "unbounded-tangent", "rotating-flow", "energy-solutions"]),
    ("20", "双无界谱的稳定性", [
        "rotating-chart", "energy-stability", "energy-example"]),
    ("21", "两列同时非零的全维环面", [
        "full-theorem", "full-symplectic", "full-embedding", "full-sampling",
        "full-frequencies", "full-fixed", "full-example"]),
    ("22", "全维环面附近的长时间稳定", [
        "jet-theorem", "jet-chart", "jet-normal", "jet-stability", "jet-flow"]),
    ("23", "可计算的稳定时间尺度", [
        "effective-time", "effective-series", "effective-transport", "effective-smooth",
        "effective-stability"]),
    ("24", "原物理作用量上的全维定理", [
        "site-theorem", "site-pair", "site-weight", "site-kam", "site-sampling"]),
    ("25", "跨块耦合与分组反馈", [
        "site-stability", "site-example", "site-feedback"]),
    ("26", "临界链上的解析正规化", [
        "chain-theorem", "chain-spectrum", "chain-entropy", "chain-midpoint", "chain-synthesis"]),
    ("27", "连通链上的全维不变环面", [
        "chain-kam", "chain-physical", "chain-example"]),
    ("28", "固定三对角链与平方谱", [
        "pure-theorem", "pure-quartic", "pure-count"]),
    ("29", "相对速度下的全维迭代", [
        "pure-algebra", "pure-field", "pure-newton", "pure-physical"]),
    ("30", "纯位移弹簧与真实四次势", [
        "spring-theorem", "spring-linear", "spring-oscillator", "spring-cubic"]),
    ("31", "振幅与耦合强度的关系", [
        "spring-graph", "spring-flow", "spring-detune", "spring-uniform"]),
    ("32", "原物理空间中的长时稳定", [
        "tail-theorem", "tail-spectrum", "tail-normal", "tail-chart"]),
    ("33", "相角与尾部振子的衔接", [
        "tail-hj", "tail-front", "tail-glue", "tail-weights"]),
    ("34", "两条固定链的显式稳定时间", [
        "fast-theorem", "fast-gap", "fast-normal", "fast-hj", "fast-glue"]),
    ("35", "变分、扩张谱与体积放大", [
        "linear-theorem", "linear-frame", "linear-shear", "linear-asymptotic"]),
    ("36", "位移链的原度量", [
        "linear-defect", "linear-log", "linear-time", "linear-two"]),
]
names = [n for _,_,group in parts for n in group]
assert len(names)==len(set(names))
included = {n+".md" for n in names}
available = {f.name for f in source.glob("*.md")}
assert included == available, (sorted(included-available),sorted(available-included))
targets = {n+".md":f"chap{i:02d}" for i,n in enumerate(names,1)}
tex = []
emit = tex.append
punct = {"\\":r"\textbackslash{}", "&":r"\&","%":r"\%","#":r"\#","_":r"\_",
         "{":r"\{","}":r"\}","~":r"\textasciitilde{}","^":r"\textasciicircum{}",
         "→":r"$\to$","−":r"$-$","≤":r"$\le$","≥":r"$\ge$","≈":r"$\approx$",
         "×":r"$\times$","ℓ":r"$\ell$","ε":r"$\varepsilon$","Ω":r"$\Omega$",
         "δ":r"$\delta$","κ":r"$\kappa$","∞":r"$\infty$","↔":r"$\leftrightarrow$"}
def literal(s):
    return ''.join(punct.get(c,c) for c in s.replace("\u3000"," "))
def formula(s):
    return s.replace("⁻¹","^{-1}").replace("≤",r"\le ").replace("≥",r"\ge ")
def code(s):
    return r"\textcolor{sea}{\texttt{"+re.sub(r"([./]|\\_)",r"\1\\allowbreak{}",literal(s))+"}}"
def inline(s):
    def token(t):
        if t.startswith("$"):
            return "$"+formula(t[1:-1])+"$"
        if t.startswith("`"):
            return code(t[1:-1])
        if t.startswith("**"):
            return r"\KText{"+inline(t[2:-2])+"}"
        if t.startswith("[") and "](" in t and t.endswith(")"):
            caption,link=t[1:-1].split("](",1)
            if link in targets:
                return r"\hyperlink{"+targets[link]+"}{"+inline(caption)+"}"
            if not link.startswith("https://"):
                p=(source/link).resolve()
                assert p.is_file() and p.is_relative_to(here.parent),p
                link=repo+"/blob/"+sha+"/"+p.relative_to(here.parent).as_posix()
            return r"\href{"+link.replace("%",r"\%")+"}{"+inline(caption)+"}"
        assert "$" not in t and "`" not in t,(n,t)
        return literal(t)
    items=re.split(r"(\$[^$]+\$|`[^`]+`|\*\*[^*\n]+\*\*|\[[^\]]+\]\([^)\s]+\))",s)
    return "".join(token(t) for t in items if t)
def equation(content):
    body=formula(content.strip())
    stack=[]
    for cmd,env in re.findall(r"\\(begin|end)\{([a-zA-Z*]+)\}",body):
        if cmd=="begin":
            stack.append(env)
        else:
            assert stack and stack.pop()==env,(n,body)
    assert not stack,(n,stack,body)
    tags=re.findall(r"\\tag\{([^{}]+)\}",body)
    assert len(tags)<=1, (n,body)
    body=re.sub(r"\\tag\{[^{}]+\}","",body).strip()
    body=re.sub(r"\n\s*\n","\n",body)
    assert body and "$" not in body
    label="("+tags[0]+")" if tags else ""
    emit(r"\KDisplay{"+label+"}{%\n"+body+"\n}")
def table(rows):
    data=[[c.strip() for c in row.strip()[1:-1].split("|")] for row in rows]
    assert len(data)>2 and all(len(r)==len(data[0]) for r in data),data
    emit(r"\begin{center}\renewcommand\arraystretch{1.22}\small\begin{tabular}{@{}"+len(data[0])*"c"+r"@{}}\toprule")
    for j,row in enumerate(data):
        if j==1:
            emit(r"\midrule")
            continue
        emit(" & ".join(inline(c) for c in row)+r"\\")
    emit(r"\bottomrule\end{tabular}\end{center}")
def body(lines):
    para=[]
    def close():
        if para:
            emit(inline(" ".join(para))+r"\par")
            para.clear()
    i=0
    while i<len(lines):
        line=lines[i].strip()
        i+=1
        if not line:
            close()
        elif line=="$$":
            close()
            start=i
            while i<len(lines) and lines[i].strip()!="$$":i+=1
            assert i<len(lines),(n,start)
            equation("\n".join(lines[start:i]))
            i+=1
        elif line.startswith("## "):
            close()
            emit(r"\KSubhead{"+inline(line[3:])+"}")
        elif line.startswith("| ") and line.endswith("|"):
            close()
            start=i-1
            while i<len(lines) and lines[i].startswith("| "):i+=1
            table(lines[start:i])
        else:
            para.append(line)
    close()
def cover():
    lines = []
    for i in range(54):
        b = math.tau*i/54
        pts = []
        for k in range(97):
            a=math.tau*k/96
            v = b+2*a
            r=70+18*math.cos(v)
            x0=r*math.cos(a)
            y0=r*math.sin(a)*0.45+18*math.sin(v)*0.90
            x,y=0.945*x0-0.327*y0,0.327*x0+0.945*y0
            pts.append("({:.2f},{:.2f})".format(x,y))
        color="highlight" if i in (0,27) else "mint!" + str(40+int(29*math.cos(b))) + "!deep"
        width=".89" if i in (0,27) else ".33"
        lines.append(r"\draw[line width="+width+"pt,draw="+color+"] "+" -- ".join(pts)+";")
    return "\n".join(lines)
header=(here/"preamble.tex").read_text().replace("@@SHA@@",sha[:12]).replace("@@SOURCE@@",repo+"/tree/"+sha)
emit(header)
intro=(here/"summary.tex").read_text().replace("@@FOLD@@",chart())
emit((here/"opening.tex").read_text().replace("@@COVER@@",cover()).replace("@@MASS@@",intro))
emit(r"\clearpage\thispagestyle{fancy}\ContentsPage")
for pnum,ptitle,group in parts:
    if pnum in ("04","08","10","13","17","21","24","26","28","30","32","34","36"):
        emit(r"\clearpage\BigTitle{READING GUIDE\quad / \quad 41}{证明目录\quad 续}")
    emit(r"\ContentsGroup{"+pnum+"}{"+ptitle+"}")
    for n in group:
        f=source/(n+".md")
        title=f.read_text().splitlines()[0][2:]
        slug=targets[n+".md"]
        emit(r"\ContentsLine{"+slug+"}{"+slug[4:]+"}{"+inline(title)+"}")
for pnum,ptitle,group in parts:
    for n in group:
        print("Assembling",n)
        slug=targets[n+".md"]
        lines=(source/(n+".md")).read_text().splitlines()
        assert lines[0].startswith("# ")
        title=inline(lines[0][2:])
        emit(r"\ProofChapter{"+slug+"}{"+slug[4:]+"}{"+pnum+"}{"+ptitle+"}{"+title+"}")
        body(lines[1:])
if (here/"closing.tex").exists():
    emit((here/"closing.tex").read_text())
emit(r"\end{document}")
(here/"KAM-Return-v41.tex").write_text("\n".join(tex)+"\n")
print("Chapters",len(names),"displays",sum(t.startswith(r"\KDisplay{") for t in tex))

