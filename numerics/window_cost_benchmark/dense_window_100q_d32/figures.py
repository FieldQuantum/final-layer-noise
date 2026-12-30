"""Vector figures for the conditional TV scan."""
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import os
from scan import ROOT as HOME,OUT,read
import math
import json
P=HOME/'output'/'pdf'
P.mkdir(exist_ok=True,parents=True)
fonts=Path(os.environ.get("FONT_DIR","/System/Library/Fonts/Supplemental"))
for key,name in [('R','Times New Roman'),('I','Times New Roman Italic'),('B','Times New Roman Bold'),
                 ('A','Arial'),('AB','Arial Bold')]:
    pdfmetrics.registerFont(TTFont(key,str(fonts/(name+'.ttf'))))
ink='#132B3F'; shade='#41596E'; grid='#D8E2E7'; blue='#135AB1'; teal='#007965'
warm='#BB5217'; pale='#D4E6FC'; mint='#BCE8DC'; gray='#637582'
W=1016;H=616
def start(name,title):
    global c
    c=canvas.Canvas(str(P/(name+'.pdf')),pagesize=(W,H),invariant=1)
    c.setTitle(title)
    c.setAuthor('Readout noise | numerical analysis')
    text(37,29,title,20,'B')
def end():
    c.showPage()
    c.save()
def text(a,b,label,size=12,font='R',col=ink,align='l'):
    width=pdfmetrics.stringWidth(label,font,size)
    a-=width*dict(l=0,r=1,m=.5)[align]
    assert a>0 and a+width<W and b>0 and b<H,(a,b,label,width)
    c.setFillColor(HexColor(col))
    c.setFont(font,size)
    c.drawString(a,H-b,label)
def vertical(a,b,label,size=14):
    c.saveState()
    c.translate(a,H-b)
    c.rotate(90)
    c.setFillColor(HexColor(ink))
    c.setFont('R',size)
    if '_' in label:
        before,small,after=label.split('_')
        sm=.68*size
        off=-.5*(pdfmetrics.stringWidth(before+after,'R',size)+pdfmetrics.stringWidth(small,'R',sm))
        c.drawString(off,0,before)
        off+=pdfmetrics.stringWidth(before,'R',size)
        c.setFont('R',sm)
        c.drawString(off,-.23*size,small)
        c.setFont('R',size)
        c.drawString(off+pdfmetrics.stringWidth(small,'R',sm),0,after)
    else:
        c.drawCentredString(0,0,label)
    c.restoreState()
def line(a,b,u,v,col=grid,w=.6,dash=None):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.setDash(dash or [])
    c.line(a,H-b,u,H-v)
    c.setDash([])
def box(x,y,w,h,fill):
    c.setFillColor(HexColor(fill))
    c.rect(x,H-y-h,w,h,stroke=0,fill=1)
def dot(a,b,r,fill=warm,edge='#FFFFFF',w=1):
    c.setFillColor(HexColor(fill));c.setStrokeColor(HexColor(edge))
    c.setLineWidth(w)
    c.circle(a,H-b,r,stroke=1,fill=1)
def curve(pts,color,width=1.15,fill=None):
    p=c.beginPath()
    p.moveTo(pts[0][0],H-pts[0][1])
    for a,b in pts[1:]:p.lineTo(a,H-b)
    if fill:
        p.close()
        c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(color));c.setLineWidth(width)
    c.drawPath(p,fill=int(bool(fill)),stroke=int(width>0))
def band(lo,hi,col,fill):
    curve(lo+hi[::-1],col,0,fill)
    for ps in [lo,hi]:curve(ps,col)
def label(a,b,txt,col,fill):
    box(a,b-10,21,9,fill)
    line(a,b-10,a+21,b-10,col,1.)
    line(a,b-1,a+21,b-1,col,1.)
    text(a+28,b,txt,11.6,'A',col)
def frame(a,b,top,bot):
    for u,v,s,t in [(a,top,b,top),(a,bot,b,bot),(a,top,a,bot),(b,top,b,bot)]:
        line(u,v,s,t,ink,.95)
def tx(x,top,bot,lab):
    line(x,top,x,bot)
    line(x,bot,x,bot-4,ink,.75)
    text(x,bot+16,lab,12.4,'R',ink,'m')
def ty(y,a,b,lab):
    line(a,y,b,y)
    line(a,y,a+4,y,ink,.75)
    text(a-8,y+4,lab,12.6,'R',ink,'r')
def table(name):
    return [{k:float(v) if v else None for k,v in r.items()} for r in read(OUT/name)]

eps=(.10,.20,.50)
cols=(blue,warm,teal)
tints=('#E3EFFD','#FCEADD','#E2F3ED')
cf=table('window_steps.csv')
steps=[[r for r in cf if r['epsilon']==e] for e in eps]
spans=[r['unknown_span'] for r in json.loads((OUT/'summary.json').read_text())['targets']]
ticks=[2,5,10,20,50,100,200,500,1000]
C9=steps[0][-1]['log10_real_FLOPs']
C0=steps[0][0]['log10_real_FLOPs']

def subtitle():
    text(977,28,'10 × 10     /     n = 100     /     d = 32',14,'I',shade,'r')
def scale(a,b):
    return lambda v:a+9+math.log(v/2)/math.log(500)*(b-a-18)
def tag(a,y,j):
    text(a,y,'ε',15,'I',cols[j])
    text(a+6.5,y+2.7,'TV',8.3,'R',cols[j])
    text(a+20,y,'= %.2f'%eps[j],14,'B',cols[j])
def symbol(x,y,j,sc=1,white=False):
    c.setFillColor(HexColor('#FFFFFF' if white else cols[j]))
    c.setStrokeColor(HexColor(cols[j]))
    c.setLineWidth(1.25*sc)
    if j==0:
        c.circle(x,H-y,5.2*sc,stroke=1,fill=int(white))
    elif j==1:
        s=3*sc
        c.rect(x-s,H-y-s,2*s,2*s,stroke=1,fill=int(white))
    else:
        curve([(x,y-2.5*sc),(x-2.2*sc,y+1.6*sc),(x+2.2*sc,y+1.6*sc)],teal,0,teal)

def zoom(j,cost):
    a,b=(78,478) if j==0 else (577,977)
    top,bot=359,523
    lo,hi=(20.465,20.500) if j==0 else (42.19,42.26)
    x=lambda v:a+(v-lo)/(hi-lo)*(b-a)
    if cost:
        y=lambda v:bot-12-(bot-top-25)*(v-283)/(317-283)
        vkey='log10_real_FLOPs'
    else:
        y=lambda v:bot-9-v*(bot-top-18)/9
        vkey='w_selected'
    text(a-40,342,'bc'[j],16.5,'AB')
    tag(a,342,j)
    u=steps[j][0]['x_end_inclusive']
    v=steps[j][-1]['x_start']
    text(b,342,'w = 1 to 6   ·   %.4f – %.4f'%(u,v),11.2,'A',shade,'r')
    box(x(u),top,b-x(u),bot-top,tints[j])
    for i in range(8):
        t=lo+(hi-lo)*i/7
        tx(x(t),top,bot,('%.3f' if not j else '%.2f')%t)
    for t in ([285,290,295,300,305,310,315] if cost else range(10)):
        ty(y(t),a,b,str(t))
    if cost:
        line(a,y(C9),b,y(C9),gray,1.2,[3,2])
    last=None
    for i,r in enumerate(steps[j]):
        p=x(max(r['x_start'],lo));q=x(min(hi,r['x_end_inclusive']))
        val=r[vkey]
        col=cols[j]
        if last is not None:line(p,y(last),p,y(val),col,1.4)
        line(p,y(val),q,y(val),col,2.2)
        if cost:
            off=-6 if i in (0,1,2,3,4,7) else 13
            text((p+q)/2,y(val)+off,'w=%d'%r['w_selected'],10.7,'B',col,'m')
        else:
            if i>0:dot(p,y(val),2.6,'#FFFFFF',col,1.2)
            if i<7:dot(q,y(val),2.6,col,col,.65)
        last=val
    frame(a,b,top,bot)
    if not cost:
        text(a+13,top+17,'Selected by TV upper bounds',10.5,'A',shade)
    vertical(a-41,(top+bot)/2,'log_10_ FLOPs' if cost else 'Selected width  w',13.2)
    text((a+b)/2,561,'Inverse replacement probability  1/γ',13.9,'R',ink,'m')
def noise_labels(a,b,y):
    text((a+b)/2,y,'Inverse replacement probability  1/γ   (log scale)',14.7,'R',ink,'m')
    text(b,y-1,'Weaker noise  →',11.2,'A',shade,'r')
def windows():
    start('window_selection','History width as readout noise decreases')
    subtitle()
    a,b=139,977
    x=scale(a,b)
    text(37,59,'a',17,'AB')
    text(64,59,'Selected history width',14,'B')
    box(299,48,21,12,tints[0]);box(320,48,21,12,tints[1])
    text(350,58,'Shading marks uncertainty in the true minimum w*',11.3,'A',shade)
    text(b,58,'187,913 noise levels',11.6,'AB',shade,'r')
    for j in range(3):
        top=75+j*66;bot=top+57
        y=lambda v:bot-8-v/9*41
        tag(39,top+33,j)
        if j<2:
            u,v=spans[j]
            box(x(u),top,x(v)-x(u),bot-top,tints[j])
        for t in ticks:
            if j==2:tx(x(t),top,bot,str(t))
            else:line(x(t),top,x(t),bot)
        for t in [0,9]:ty(y(t),a,b,str(t))
        first=2
        color=cols[j]
        last=None
        for i,r in enumerate(steps[j]):
            w=r['w_selected']
            p=x(r['x_start']);q=x(r['x_end_inclusive'])
            if last is not None:line(p,y(last),p,y(w),color,1.7)
            line(p,y(w),q,y(w),color,2)
            last=w
        if j<2:
            text(x(u)-10,top+20,'w = 0',11.8,'B',color,'r')
            text(x(v)+13,bot-13,'w = 9',11.8,'B',color)
            text(b-12,bot-11,'w* unresolved at %.2f–%.2f'%(u,v),11,'A',shade,'r')
        else:
            text(b-12,top+21,'w = 0 throughout',11.5,'AB',teal,'r')
        frame(a,b,top,bot)
    noise_labels(a,b,304)
    line(37,317,977,317,grid,.85)
    zoom(0,False)
    zoom(1,False)
    line(37,574,977,574,grid,.85)
    text(37,593,'Each step uses the smallest width whose estimated upper bound on mean conditional TV meets the target. The selection is monotone.',11.25,'A',ink)
    text(37,608,'Zoom spacing is 0.0001 in 1/γ. Steps 1–6 depend on the moment allowance. Reducing it from 0.00001 to 0.000001 removes these steps.',11,'A',shade)
    end()

def costs():
    start('dense_cost','Window sampling cost from conditional Haar TV bounds')
    subtitle()
    a,b=81,977; top,bot=78,264
    x=scale(a,b)
    y=lambda v:bot-(v-282)*(bot-top)/36
    text(34,61,'a',16.5,'AB')
    for j in range(3):
        z=95+158*j
        symbol(z,55,j,[1.,1.45,2.15][j])
        tag(z+17,59,j)
    line(585,55,614,55,gray,1.5,[2.8,3])
    text(625,59,'Full TN  (w = 9)',12.7,'R',shade)
    text(b,59,'187,913 noise levels',11.6,'AB',shade,'r')
    for j in (0,1):
        u,v=spans[j]
        box(x(u),top,x(v)-x(u),bot-top,tints[j])
    for t in ticks:tx(x(t),top,bot,str(t))
    for t in range(285,316,5):ty(y(t),a,b,str(t))
    line(a,y(C9),b,y(C9),gray,1.3,[3,3])
    for j in range(3):
        col=cols[j]
        last=None
        for r in steps[j]:
            p=x(r['x_start']);q=x(r['x_end_inclusive'])
            v=r['log10_real_FLOPs']
            if last is not None:line(p,y(last),p,y(v),col,1.52)
            if v!=C9:line(p,y(v),q,y(v),col,.95)
            last=v
    for i in range(76):
        t=2*500**(i/75)
        vals=[next(r['log10_real_FLOPs'] for r in rows if t<=r['x_end_inclusive']+1e-9) for rows in steps]
        for j,v in enumerate(vals):
            s=([.78,.87,.83] if vals.count(v)==3 else
                  ([.8,.89,1.35] if vals.count(v)==2 else [.75,1.22,1.7]))
            symbol(x(t),y(v),j,s[j])
    for j in (0,1):
        xpos=x(steps[j][0]['x_end_inclusive'])
        text(xpos+10,top+23,'Zoom %s'%('bc'[j]),11.3,'AB',cols[j])
    frame(a,b,top,bot)
    vertical(29,(top+bot)/2,'log_10_ (estimated real FLOPs per sample)',13.)
    noise_labels(a,b,304)
    line(37,317,b,317,grid,.9)
    zoom(0,True);zoom(1,True)
    line(37,574,b,574,grid,.9)
    text(37,593,'Shading marks rates where the minimum width is unresolved. Symbols are thinned for display. The steps use the TV upper-bound rule.',11.1,'A',ink)
    text(37,608,'The original path estimates can exceed Full TN at smaller w. These peaks depend on contraction choices and do not represent measured times.',10.95,'A',shade)
    end()
if __name__=='__main__':
    windows()
    costs()

