import sys,os,glob,xml.etree.ElementTree as ET
D=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'dl', 'x', 'ISA_A64_xml_A_profile-2026-09')
pats=[]
for f in glob.glob(D+'/*.xml'):
    try: r=ET.parse(f).getroot()
    except Exception: continue
    for rd in r.iter('regdiagram'):
        if rd.get('form')!='32': continue
        mask=val=0; cons=[]
        for b in rd.iter('box'):
            hi=int(b.get('hibit')); w=int(b.get('width','1'))
            bits=''
            for c in b.iter('c'):
                t=c.text or ''
                n=int(c.get('colspan','1'))
                bits+= t if len(t)==n and set(t)<=set('01x') else 'x'*n
            if b.get('constraint'): cons.append((hi,w,b.get('constraint')))
            if len(bits)!=w: bits='x'*w
            for i,ch in enumerate(bits):
                p=hi-i
                if ch in '01': mask|=1<<p; val|=int(ch)<<p
        pats.append((os.path.basename(f),rd.get('psname'),mask,val,cons))
def ok(enc,cons):
    for hi,w,c in cons:
        fld=(enc>>(hi-w+1))&((1<<w)-1)
        s=format(fld,'0%db'%w)
        c=c.strip()
        if c.startswith('!='):
            for alt in c[2:].split(','):
                alt=alt.strip().replace(' ','')
                if all(a in 'x'+b for a,b in zip(alt,s)) and len(alt)==w: return False
    return True
for a in sys.argv[1:]:
    enc=int(a.replace('_',''),2)
    m=[(f,p) for f,p,mk,v,c in pats if enc&mk==v and ok(enc,c)]
    print(a, m)
