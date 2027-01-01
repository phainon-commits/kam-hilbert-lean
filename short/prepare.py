"""Build a standalone source. Reuse the figure and check the cited data exactly."""
import json, sys, os, re
from pathlib import Path
from fractions import Fraction as Q
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"book"))
from chart import chart

src=Path("brief.tex").read_text()
index=json.loads(Path("long-inspection.json").read_text())
assert index["commit"] in src and index["index_ok"]
assert (index["pages"],len(index["chapter_pages"])) == (478,148)
assert len(re.findall(r'\\headpage\{[1-8]\}',src))==8
for line in src.splitlines():
    if "&" in line and "--" in line:
        _,chs,pages=line.split("&")
        nums=[int(ch.split("--")[0]) for ch in chs.split("，")]
        actual=[index["chapter_pages"][m-1] for m in nums]
        assert actual == [int(x) for x in re.findall(r'\d+',pages)], (line,actual)
notes=set(re.findall(r'\\noteurl\{([a-z0-9-]+)\}',src))
assert len(notes)>12
assert all((root/"notes"/(x+".md")).is_file() for x in notes)
geo=json.loads((root/"geometry"/"reference"/"geometry-160.json").read_text())
assert geo["n"]==160 and Q(geo["radius"])==Q(405,1000)
assert Q(geo["x_at_radius"][1])<Q(291,1000)<Q(3,10)<Q(geo['fold']['x'][0])
def encloses(interval,lo,hi):
    l,r=map(Q,interval)
    return Q(lo)<l<=r<Q(hi)
assert encloses(geo["fold"]["x"],"0.30318","0.30320")
assert '0.30318<x_*<0.30320' in src
rows=re.findall(r'\$\((0\.\d+),(0\.\d+)\)\$\s*&\s*\$\((0\.\d+),(0\.\d+)\)\$',src)
assert len(rows)==2
for (a,b,c,d),proof in zip(rows,geo["double"]["3/10"],strict=True):
    assert encloses(proof['u'],a,b) and encloses(proof['mass'],c,d)
assert Q(rows[0][2])-Q(rows[1][3])==Q(16403,1000000)
figure=chart().replace(r'\begin{center}',r'\par\begingroup\centering').replace(r'\end{center}',r'\par\endgroup')
assert src.count('@@CHART@@')==src.count('@@COMMIT@@')==1
src=src.replace('@@CHART@@',figure).replace('@@COMMIT@@',os.environ['GITHUB_SHA'])
Path("KAM-Return-v41-short.tex").write_text(src)
print("Bound source to 7 chapter starts,",len(notes),"note references and both certified mass brackets.")

