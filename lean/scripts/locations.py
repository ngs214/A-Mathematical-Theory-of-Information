"""Regenerate the source map and check line coverage against the immutable archive."""
import re,sys,zipfile,collections,csv,hashlib
from pathlib import Path
if not __debug__:raise RuntimeError('do not use -O')
root=Path(__file__).resolve().parents[1]
rev=root/'review'
def rd(f):
    return list(csv.DictReader((rev/f).open(encoding='utf-8-sig'),delimiter='\t'))
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(Path(sys.argv[1]))=='b695871b766b1f2e15f91bfac60dd6cc6614e46bf1dbe2b5c11cc7d8ac6f574b'
assert digest(rev/'targets.tsv')=='1b948c3c3842ab78661be14589b3e9c06704a47dcc8b6c37f25512e9ec3e897f'
paper=zipfile.ZipFile(sys.argv[1])
def text(k):return paper.read(k).decode('utf-8-sig')
order=[f+'.tex' for f in re.findall(r'\\input\{([^}]+)\}',text('main.tex'))]
assert len(order)==13 and len(set(order))==13
doc={s:text(s).splitlines() for s in order}
def extract(k,a,b):return ' '.join(doc[k][a-1:b])
rows=rd('coverage.tsv')
items=rd('extra.tsv')
statements={r['id']:r for r in rd('statements.tsv')}
parts=rd('passage-review.tsv')
loc=collections.defaultdict(set)
dd=collections.defaultdict(set)
for f in ('types.tsv','extra-types.tsv'):
    for t in rd(f):dd[t['item']].add(t['name'])
claimed=collections.Counter()
for r in rows:
    k=r['file'];a=int(r['line']);b=int(r['end_line']);key=r['number']
    assert statements[key]['LaTeX']==extract(k,a,b) and '{'+r['label']+'}' in extract(k,a,b)
    for i in range(a,b+1):
        loc[k,i].add(key)
        claimed[k,i]+=1
for r in parts:
    k=r['file'];a=int(r['start']);b=int(r['end'])
    assert extract(k,a,b)==r['LaTeX']
    for i in range(a,b+1):claimed[k,i]+=1
for r in items:
    k=r['file'];a=int(r['start']);b=int(r['end'])
    assert r['LaTeX']==extract(k,a,b)
    if r['status']!='BACKGROUND':
        for i in range(a,b+1):loc[k,i].add(r['item'])
for k,lines in doc.items():
    for i,line in enumerate(lines,1):
        if line.strip():assert claimed[k,i]==1,(k,i,line)
types=collections.Counter()
count=0
with (rev/'displays.tsv').open('w',encoding='utf8',newline='') as outf:
    out=csv.writer(outf,delimiter='\t')
    out.writerow(['id','file','start','end','environment','labels','items','declarations','LaTeX'])
    for k in order:
        lines=doc[k]
        src='\n'.join(lines)
        for m in re.finditer(r'\\\[.*?\\\]|\\begin\{(equation|align|tabular)\}.*?\\end\{\1\}',src,re.S):
            a=1+src.count('\n',0,m.start());b=1+src.count('\n',0,m.end())
            ids=set()
            for i in range(a,b+1):
                assert loc[k,i],(k,i,'display has no mathematical link')
                ids.update(loc[k,i])
            names=sorted(set().union(*(dd[key] for key in ids)))
            assert names,(k,a,b,ids)
            typ=m[1] or 'displaymath';types[typ]+=1
            labels=re.findall(r'\\label\{([^}]+)\}',m[0])
            count+=1
            out.writerow(['M%03d'%count,k,a,b,typ,' '.join(labels),' '.join(sorted(ids)),
                ' '.join(names),' '.join(m[0].split())])
assert types==dict(displaymath=155,equation=101,align=3,tabular=1)
print('Source partition',len(order),'files',sum(bool(s.strip()) for p in doc.values() for s in p),'nonblank lines')
print('Displays',count,dict(types))
