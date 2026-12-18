from pathlib import Path
import json, csv, re, hashlib, sys, zipfile
base=Path(__file__).resolve().parents[1]
src=base/'Information'
modules=sorted('Information.'+f.stem for f in src.glob('*.lean'))
entry=base/'Information.lean'
wanted=''.join(f'import {m}\n' for m in modules)
if not entry.exists() or entry.read_text(encoding='utf8')!=wanted:
    entry.write_bytes(wanted.encode('utf8'))
if len(sys.argv)==1: sys.exit()
z=Path(sys.argv[1])
assert hashlib.sha256(z.read_bytes()).hexdigest()=='b695871b766b1f2e15f91bfac60dd6cc6614e46bf1dbe2b5c11cc7d8ac6f574b'
archive=zipfile.ZipFile(z)
def read(f):return archive.read(f).decode('utf-8-sig')
order=[f+'.tex' for f in re.findall(r'\\input\{([^}]+)\}',read('main.tex'))]
assert len(order)==13
assert all(read(f)==(base/'paper'/f).read_bytes().decode('utf-8-sig') for f in order)
review=base/'review'
items=list(csv.DictReader((review/'targets.tsv').open(encoding='utf-8-sig'),delimiter='\t'))
assert len(items)==61
with (review/'statements.tsv').open('w',encoding='utf8',newline='') as fp, (review/'passages.tsv').open('w',encoding='utf8',newline='') as fq:
    w=csv.writer(fp,delimiter='\t'); p=csv.writer(fq,delimiter='\t')
    w.writerow(['id','file','lines','label','LaTeX'])
    p.writerow(['file','start','end','context','formula','status','LaTeX'])
    for f in order:
        parts=read(f).splitlines()
        excl=set()
        for t in items:
            if t['file']!=f: continue
            i,j=int(t['line']),int(t['end_line'])
            s=' '.join(parts[i-1:j]);assert '{'+t['label']+'}' in s
            w.writerow([t['number'],f,f'{i}-{j}',t['label'],s]);excl.update(range(i,j+1))
        start=None; mode='text'
        for k,s in enumerate(parts+[''],1):
            if k in excl: s=''
            if '\\begin{proof}' in s: mode='proof'
            if s.strip() and start is None: start=k
            if start and (not s.strip() or '\\end{proof}' in s or '\\]' in s or re.search(r'\\end\{(equation|align|tabular)\*?\}',s)):
                j=k if s.strip() else k-1
                txt=' '.join(parts[start-1:j])
                p.writerow([f,start,j,mode,int(any(x in txt for x in ['$','\\[','\\begin{equation}','\\begin{align}','\\begin{tabular}'])),'PENDING',txt]);start=None
            if '\\end{proof}' in s:mode='text'
print(len(items),order)
