"""Independent assertion links, source excerpts, and gaps in passage review."""
import sys, json, re, csv, collections
from pathlib import Path as P
root=P(__file__).resolve().parents[1]
rev=root/'review'
tag=sys.argv[1]
loc='logs/rebuild-'+tag+'/audit.jsonl'
decl={r['name']:r for r in map(json.loads,(root/loc).read_text(encoding='utf8').splitlines())}
def read(p):return list(csv.DictReader((rev/p).open(encoding='utf-8-sig'),delimiter='\t'))
rows={t['number']:t for t in read('coverage.tsv')}
parts=read('passages.tsv')
doc={k:(root/'paper'/k).read_text(encoding='utf-8-sig').splitlines()
    for k in {r['file'] for r in parts} if (root/'paper'/k).is_file()}
orig={r['item']:r['LaTeX'] for r in read('extra.tsv')} if (rev/'extra.tsv').exists() else {}
refs=collections.defaultdict(list)
effective={}
missing=[]
count=collections.Counter()
seen=collections.Counter()
with (rev/'extra.tsv').open('w',encoding='utf8',newline='') as f, (rev/'extra-types.tsv').open('w',encoding='utf8',newline='') as g:
    w=csv.writer(f,delimiter='\t');q=csv.writer(g,delimiter='\t')
    w.writerow(['item','file','start','end','status','links','review','evidence','LaTeX'])
    q.writerow(['item','module','name','type','axioms','dependencies'])
    for path in sorted(rev.glob('extra_*.txt')):
        for s in path.read_text(encoding='utf-8-sig').splitlines():
            if not s.strip() or s.startswith('#'):continue
            section,span,status,names,note=[a.strip() for a in s.split('|',4)]
            assert status in ('PROVED','REUSE','OPEN','PARTIAL','BACKGROUND','REFUTED','DEFINED'),s
            k='sections/'+section+'.tex'
            assert k in {r['file'] for r in parts},s
            a,*b=map(int,span.split('-'));b=b[0] if b else a
            assert a<=b and a>=1 and (k not in doc or b<=len(doc[k])),s
            slot=section+'-'+str(a);seen[slot]+=1
            key=slot+'-'+str(seen[slot])
            for i in range(a,b+1):refs[k,i].append(key)
            linked=[]
            for name in names.split():
                if name=='-':continue
                if name.startswith('@'):
                    r=rows[name[1:]]
                    if r['status'] not in ('PROVED','DEFINED') and status!='OPEN':status='RECHECK'
                    linked.extend(r['lean_declarations'].split())
                    continue
                linked.append(name if name.startswith('Info.') else 'Info.'+name)
            for name in dict.fromkeys(linked):
                if name not in decl:
                    missing.append((key,name))
                    if status!='OPEN':status='RECHECK'
                    continue
                r=decl[name]
                q.writerow([key,r['module'],name,' '.join(r['type'].split()),','.join(r['axioms']),','.join(r['deps'])])
            if status in ('PROVED','REUSE','DEFINED') and not linked:status='RECHECK'
            effective[key]=status
            count[status]+=1
            quote=' '.join(doc[k][a-1:b]) if k in doc else orig.get(key,'')
            assert quote,key
            w.writerow([key,k,a,b,status,names,note,loc if linked else '',quote])
un=collections.Counter()
with (rev/'passage-review.tsv').open('w',encoding='utf8',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(parts[0])+['linked_items','unclassified_lines'],delimiter='\t')
    w.writeheader()
    for r in parts:
        k=r['file'];lo=int(r['start']);hi=int(r['end'])
        links=set()
        gaps=[]
        for i in range(lo,hi+1):
            cases=refs[k,i]
            links.update(cases)
            if not cases:gaps.append(i)
        r['status']='UNCLASSIFIED' if gaps else ('CHECK' if any(effective[v] in ('RECHECK','OPEN','PARTIAL') for v in links) else 'LINKED')
        if gaps:un[k]+=len(gaps)
        w.writerow(dict(r,linked_items=','.join(sorted(links)),unclassified_lines=','.join(map(str,gaps))))
print(count,'bad links',len(missing),missing[:50])
print('lines awaiting classification',dict(un))
