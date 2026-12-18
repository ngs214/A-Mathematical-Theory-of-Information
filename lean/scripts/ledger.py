import json,csv,sys,collections
from pathlib import Path as P
root=P(__file__).resolve().parents[1]
rev=root/'review'
tag=sys.argv[1]
loc='logs/rebuild-'+tag+'/audit.jsonl'
decl={r['name']:r for r in map(json.loads,(root/loc).read_text(encoding='utf8').splitlines())}
rows=list(csv.DictReader((rev/'targets.tsv').open(encoding='utf-8-sig'),delimiter='\t'))
mapping={a:(b,c,d) for a,b,c,d in [s.split('|') for s in (rev/'links.txt').read_text(encoding='utf8').splitlines() if s.strip()]}
missing=[]
with (rev/'types.tsv').open('w',encoding='utf8',newline='') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['item','location','module','name','type','axioms','dependencies'])
 for t in rows:
    i=t['number'];status,names,note=mapping.get(i,('OPEN','','未验收'))
    ok=[]
    for name in names.split():
        key='Info.'+name
        if key not in decl:
            missing.append((i,key));status='RECHECK';continue
        r=decl[key];ok.append(key)
        w.writerow([i,t['file']+':'+t['line']+'-'+t['end_line'],r['module'],key,' '.join(r['type'].split()),','.join(r['axioms']),','.join(r['deps'])])
    t.update(status=status,lean_declarations=' '.join(ok),semantic_review=note,evidence=loc if ok else '')
with (rev/'coverage.tsv').open('w',encoding='utf8',newline='') as f:
 w=csv.DictWriter(f,list(rows[0]),delimiter='\t');w.writeheader();w.writerows(rows)
print('unresolved links:',missing)
print(collections.Counter(t['status'] for t in rows))
print({s:[t['number'] for t in rows if t['status']==s] for s in ('PARTIAL','RECHECK','OPEN')})
