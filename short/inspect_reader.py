"""Remote checks and full, page-by-page render for editorial review."""
from pathlib import Path
import re, hashlib, json, os, subprocess as sp, unicodedata

pdf=Path("KAM-Return-v41-short.pdf")
def out(*cmd):
    return sp.check_output(cmd,text=True)

log=pdf.with_suffix(".log").read_text(errors="replace")
texts=out("pdftotext","-layout",pdf,"-").strip().split("\f")
clean=["".join(unicodedata.normalize("NFKC",s).split()) for s in texts]
tokens=["同一个频隙","扰动能量是零","两个交点","固定整条链","六个位置","原始样本","振子归零","核对文中的结论"]
png=Path("previews")
png.mkdir(exist_ok=True)
for j,t in enumerate(clean,1):
    print("PAGE",j,len(t),t[:36]," ... ",t[-28:])
    sp.run(["pdftoppm","-f",str(j),"-l",str(j),"-singlefile","-scale-to","1250",
         "-png",pdf,png/f"p{j:02d}"],check=True)
problems=[s for s in log.splitlines() if any(x in s for x in ("Overfull ","Missing character:",
        "undefined references","multiply defined","Token not allowed","Font Warning:","not loadable"))]
urls=out("pdfinfo","-url",pdf)
fonts=out("pdffonts",pdf)
print(fonts)
print("CHECK",len(clean),"pages,",urls.count("https://"),"external link annotations.")
print("Problems:",problems[:20])
miss=[(j,s) for j,s in enumerate(tokens) if j>=len(clean) or s not in clean[j]]
print("Missing page anchors",miss)
heads=[s for s in log.splitlines() if "Warning:" in s]
print("WARNINGS",heads[:12])
expected=["0.286150","0.286152","0.269745","0.269747","0.30318","0.30320",
          "290","478","平方谱","物理","等分布","非零","有理数","尚未通过"]
report={"commit":os.environ['GITHUB_SHA'],"pages":len(clean),"page_sizes":[len(s) for s in clean],
        "sha256":hashlib.sha256(pdf.read_bytes()).hexdigest(),"missing_titles":miss,
        "missing_terms":[s for s in expected if s not in "".join(clean)],"problems":problems,
        "pdf_annotations":urls.count("https://"),"rendered":sorted(s.name for s in png.glob("*.png"))}
links=set(re.findall(r'https://[^\s]+',urls))
repo='https://github.com/phainon-commits/kam-hilbert-lean/'
longrev=json.loads(Path('long-inspection.json').read_text())['commit']
proofrev='6ba687b3f34be22b6c55963aa9076683b8f26e79'
def known(url):
    if not url.startswith(repo):
        return False
    addr=url[len(repo):]
    if addr.startswith('blob/'):
        _,rev,file=addr.split('/',2)
        return rev in (longrev,proofrev) and '..' not in file and (Path('..')/file).is_file()
    if addr.startswith('tree/'):
        return addr=='tree/'+report['commit']+'/short'
    return addr in {'actions/runs/'+n for n in ['53088797238','53094547895','52616046016','53091364975']}
bad_links=sorted(link for link in links if not known(link))
print('Source and record destinations',len(links),'unrecognized',bad_links)
report['destinations']=len(links)
report['unrecognized_urls']=bad_links
report['embedded_fonts']=all(re.search(r'\byes\s+(?:yes|no)\s+(?:yes|no)\s+\d+\s+\d+\s*$',line) is not None for line in fonts.splitlines()[2:])
Path("inspection.json").write_text(json.dumps(report,ensure_ascii=False,indent=2))
print("Missing terms",report["missing_terms"])
assert len(clean)==8 and not miss and min(map(len,clean))>=240
assert not problems and not report["missing_terms"]
assert "NotoSerifCJK" in fonts and "NotoSansCJK" in fonts
assert report["embedded_fonts"] and not bad_links and len(links)>=20
assert report["pdf_annotations"]>=16
for link in ("53088797238","53094547895","52616046016","53091364975","geometry-160.json"):
    assert link in urls,link
print("EIGHT PAGE READER PASSED",report["sha256"])

