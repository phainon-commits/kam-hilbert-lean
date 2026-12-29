"""Isolated positive and negative controls for compilation and axiom audit."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
flag=["lean","-j2","-s262144","-DwarningAsError=true"]
def expect(cmd,cwd,needle,accepted):
    proc=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                        text=True,encoding="utf8",timeout=180)
    if (proc.returncode==0)!=accepted or needle not in proc.stdout:
        raise RuntimeError((cmd,proc.returncode,needle,proc.stdout[-2500:]))
    return proc.stdout

def check():
    base=ROOT/"evidence"
    base.mkdir(exist_ok=True)
    results=[]
    with tempfile.TemporaryDirectory(dir=ROOT/".build") as tmp:
        wd=Path(tmp)
        # Keep the failing examples outside all imports used for the actual proof.
        os.environ["LEAN_PATH"]=str(wd)+os.pathsep+os.environ["LEAN_PATH"]
        incorrect=wd/"Incorrect.lean"
        incorrect.write_text("example : (0 : Nat) = 1 := by rfl\n")
        expect(flag+[incorrect],wd,"error",False)
        results.append("rejected false equality")
        for name,source,success,needle in [
            ("Valid","theorem trivial_identity (x : Nat) : x = x := rfl\n",True,"AUDIT Valid "),
            ("Extra","axiom extraPrinciple : False\n",False,"extraPrinciple"),
        ]:
            p=wd/(name+".lean")
            p.write_text(source)
            expect(flag+["-R",str(wd),"-o",str(wd/(name+".olean")),str(p)],wd,"",True)
            template=(ROOT/"ci"/"Audit.txt").read_text().replace("import KAMReturn","import "+name)
            test=wd/("Check"+name+".lean")
            test.write_text(template.replace("__MODULES__",chr(96)+name))
            answer=expect(flag+[str(test)],wd,needle,success)
            if not success and "rejected" not in answer:
                raise RuntimeError("failure unrelated to forbidden principle")
            results.append("accepted reflexivity" if success else "rejected fresh axiom")
    (base/"controls.txt").write_text("\n".join(results)+"\n")
    print("CONTROL PASS",*results,sep="\n")

if __name__=="__main__":
    check()

