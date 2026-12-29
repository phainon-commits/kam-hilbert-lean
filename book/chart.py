"""Draw the analytic two-branch curve in the front matter with vector paths."""
from pathlib import Path
import json, math

ROOT=Path(__file__).resolve().parents[1]
ref=ROOT/'geometry'/'reference'


def chart():
    geo=json.loads((ref/'geometry-160.json').read_text())
    curve=json.loads((ref/'curve-160.json').read_text())
    assert curve['source']==geo['source'] and curve['residual']==geo['residual']
    step=[a/curve['unit'] for a in curve['a']]
    critical=float(geo['fold']['u'][0])
    def point(u):
        a=0.0
        for b in reversed(step):
            a=a*u+b
        k=11*u*u/14
        return a/(1-2*k),(.5-k)/math.sqrt(2)
    def px(x): return (x-.282)/.024*133
    def py(m): return (m-.258)/.044*68
    def at(u):
        x,y=point(u)
        return f"({px(x):.4f},{py(y):.4f})"
    lines=[r'\begin{center}\begin{tikzpicture}[x=1mm,y=1mm,font=\sffamily\small]',
           r'\fill[fog!62] (0,0) rectangle (133,68);']
    for k in (26,27,28,29,30):
        y=py(k/100)
        lines.extend([rf'\draw[muted!19] (0,{y:.3f}) -- (133,{y:.3f});',
                      rf'\node[anchor=east,text=muted] at (-.7,{y:.3f}) {{0.{k}}};'])
    for k in (282,288,294,300,306):
        x=px(k/1000)
        lines.extend([rf'\draw[muted!19] ({x:.3f},0) -- ({x:.3f},68);',
                      rf'\node[anchor=north,text=muted] at ({x:.3f},0) {{0.{k}}};'])
    lines.extend([r'\node[anchor=west,text=deep] at (0,72.5) {物理质量 $m$};',
                  r'\node[anchor=east,text=muted] at (133,72.5) {同一相对频隙 $\delta=1/2$};',
                  r'\node[anchor=east,text=deep] at (134,-10) {扰动强度 $|\varepsilon|$};',
                  r'\begin{scope}\clip (0,0) rectangle (133,68);',
                  r'\draw[muted,densely dashed] (99.75,0) -- (99.75,68);'])
    for a,b,color in ((.30,critical,'sea'),(critical,.405,'rust')):
        pts=[at(a+(b-a)*j/96) for j in range(97)]
        lines.append(r'\draw[line width=1.5pt,line join=round,'+color+'] '+" -- ".join(pts)+';')
    lines.append(r'\end{scope}')
    for row,color in zip(geo['double']['3/10'],('sea','rust')):
        u=float(row['u'][0])
        m=float(row['mass'][0])
        x0,y0=point(u)
        assert abs(x0-.30)<1e-8 and abs(y0-m)<1e-8
        x,y=px(x0),py(y0)
        loc=at(u)
        dy=-5.7 if color=='sea' else 5.4
        lines.append(r'\draw['+color+'] '+loc+f' -- (92,{y+dy:.3f}) -- (86,{y+dy:.3f});')
        lines.append(r'\filldraw[fill='+color+',draw=white,line width=.95pt] '+loc+' circle (1.55mm);')
        lines.append(r'\node[anchor=east,text='+color+r',fill=fog!82,inner sep=2pt] at (85,'+
                     f'{y+dy:.3f})'+r' {$m\approx '+f'{m:.8f}'+r'$};')
    lines.extend([r'\filldraw[draw=deep,fill=highlight,line width=.75pt] '+at(critical)+' circle (1.45mm);',
                  r'\node[text=deep,anchor=south] at (118,34) {折点};',
                  r'\node[anchor=west,text=sea] at (5,48) {原点支};',
                  r'\node[anchor=west,text=rust] at (5,8) {折返支};',
                  r'\end{tikzpicture}\end{center}'])
    return '\n'.join(lines)

