"""Make a standalone, asset-free Chinese teaching companion."""
import json, os, sys, re
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
here=Path(__file__).resolve().parent
root=here.parent
sys.path.insert(0,str(root/'geometry'))
from shape import project,inverse_series,verify
from lean_bridge import generate

scale=10**24


def exact(q):
    v=F(q)*scale
    assert v.denominator==1
    return str(v.numerator)


def main():
    assert __debug__
    raw=json.loads((root/'geometry/reference/curve-160.json').read_text())
    record=project(raw)
    geo=verify(record)
    assert geo==json.loads((root/'geometry/reference/geometry-160.json').read_text())
    fold=geo['fold']
    lo,hi=map(F,fold['x'])
    u,v=map(F,fold['u'])
    c,tails=inverse_series(record)
    denominator=(1<<184)*7**79
    weights=[]
    for v0 in c[1:]:
        z=-v0*denominator
        assert z>0 and z.denominator==1
        weights.append(str(z.numerator))
    assert tails[F('0.41')]<F(1,10**8)
    assert generate()==(root/'src/FoldCoefficients.lean').read_text(encoding='utf8')
    data=dict(D=str(denominator),B=weights,
              bounds=[[exact(y),str(-((-t.numerator*scale)//t.denominator))] for y,t in sorted(tails.items())],
              s=exact((u+v)/2),u0=exact(u),u1=exact(v),low=exact(lo),high=exact(hi),
              sqrtFloor=str(isqrt(2*scale*scale)),source=record['source'],
              commit=os.environ.get('GITHUB_SHA','local'))
    (here/'data.json').write_text(json.dumps(data,indent=2))
    html=(here/'page.html').read_text()
    for k,w in [('style',(here/'style.css').read_text()),('data',json.dumps(data,separators=(',',':'))),
                ('engine',(here/'engine.js').read_text()),('view',(here/'view.js').read_text())]:
        assert html.count('@@'+k+'@@')==1
        html=html.replace('@@'+k+'@@',w)
    assert '@@' not in html and len(html)<175000
    assert '<script src' not in html and '@import' not in html
    (here/'KAM-Return-v41.html').write_text(html)
    print("Standalone companion",len(html.encode()),"bytes")


if __name__=='__main__':
    main()

