"""Check linkage, formal source hashes, and optional independent clean rebuild agreement."""
import sys,csv,collections,json,hashlib,zipfile,re
from pathlib import Path as P
if not __debug__:raise RuntimeError('do not use -O')
root=P(__file__).resolve().parents[1]
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def table(n):
    with (root/'review'/(n+'.tsv')).open(encoding='utf-8-sig') as f:return list(csv.DictReader(f,delimiter='\t'))
def ledger(tag):
    d=root/'logs'/('rebuild-'+tag)
    r=json.loads((d/'result.json').read_bytes())
    assert set(r['axioms']) <= {'Quot.sound','propext','Classical.choice'}
    assert r['public_fingerprint']==digest(d/'external.json')
    assert r['imports']==len(json.loads((d/'external.json').read_bytes()))
    actual={f.relative_to(root).as_posix():digest(f) for f in list((root/'Information').rglob('*.lean'))+[root/'Information.lean']}
    assert actual==r['hashes'] and len(actual)==r['modules']
    mods={k[:-5].replace('/','.') for k in actual}
    entry=(root/'Information.lean').read_text(encoding='utf8').splitlines()
    assert sorted(entry)==sorted('import '+m for m in mods if m!='Information')
    output=(d/'Audit.log').read_text(encoding='utf8')
    assert set(re.findall(r'^IMPORT (.+)$',output,re.M))==mods
    assert 'CHECKED '+str(r['declarations']) in output
    assert 'GENERATED_OUTSIDE_CLOSURE ' in output
    for m in mods:
        log=(d/(m+'.log')).read_text(encoding='utf8')
        assert 'error:' not in log and 'declaration uses' not in log,m
    a=[json.loads(s) for s in (d/'audit.jsonl').read_text(encoding='utf8').splitlines()]
    assert len(a)==r['declarations'] and len({x['name'] for x in a})==r['distinct_names']
    assert all(x['module'] in mods and x['type'] and x['kernelType'] and set(x['axioms'])<=set(r['axioms']) for x in a)
    assert all(not re.search(r'(?:sorryAx|ofReduceBool|ofReduceNat)',d) for x in a for d in x['deps'])
    bykey={(v['module'],v['name']):v for v in a}
    assert len(bykey)==len(a)
    print(tag,'verified',r['modules'],'modules',len(a),'records',r['distinct_names'],'distinct names',r['imports'],'external modules')
    return r,bykey
tag=sys.argv[1]
stats,d=ledger(tag)
for other in sys.argv[2:]:
    r,g=ledger(other)
    assert r==stats
    assert d==g,'declaration evidence differs'
    assert digest(root/'logs'/('rebuild-'+tag)/'audit.jsonl')==digest(root/'logs'/('rebuild-'+other)/'audit.jsonl')
    print('Build evidence matches byte for byte for both declaration logs.')
direct=root/'logs/direct/all.jsonl'
if direct.is_file():
    independent=[json.loads(l) for l in direct.read_text(encoding='utf8').splitlines()]
    ax={(x['module'],x['name']):set(x['axioms']) for x in independent}
    assert len(ax)==len(independent)
    assert ax=={k:set(x['axioms']) for k,x in d.items()},'independent direct audit disagrees'
    print('Direct Lean.collectAxioms matches for all',len(ax),'declarations.')
expected=table('targets')
assert digest(root/'review/targets.tsv')=='1b948c3c3842ab78661be14589b3e9c06704a47dcc8b6c37f25512e9ec3e897f'
items=table('coverage')
assert len(expected)==len(items)==61
assert collections.Counter(x['environment'] for x in items)==dict(definition=8,theorem=12,lemma=11,proposition=15,example=4,corollary=11)
main={}
for orig,current in zip(expected,items):
    for key in ('number','environment','title','label','file','line','end_line','obligation'):
        assert orig[key]==current[key]
    assert current['status']==('DEFINED' if current['environment']=='definition' else 'PROVED')
    assert current['semantic_review'] and current['evidence']
    main[current['number']]=current['lean_declarations'].split()
assert len(main)==61
extra=table('extra')
status=collections.Counter(x['status'] for x in extra)
assert set(status)<={'DEFINED','PROVED','REUSE','BACKGROUND'},status
want={i:set(ns) for i,ns in main.items()}
for row in extra:
    key=row['item']
    assert key not in want and row['LaTeX'] and row['review']
    want[key]=set()
    for nm in row['links'].split():
        if nm=='-':continue
        if nm.startswith('@'):want[key].update(main[nm[1:]])
        else:want[key].add(nm if nm.startswith('Info.') else 'Info.'+nm)
    if row['status']!='BACKGROUND':assert want[key] and row['evidence'],key
got={k:set() for k in want}
for t in table('types')+table('extra-types'):
    item=t['item'];k=t['name'];got[item].add(k)
    x=d[t['module'],k]
    assert ' '.join(x['type'].split())==t['type'] and ','.join(x['axioms'])==t['axioms']
    assert ','.join(x['deps'])==t['dependencies']
assert want==got and all(want[i] for i in main)
p=table('passage-review')
assert len(p)==645 and all(row['status']=='LINKED' and row['linked_items'] and not row['unclassified_lines'] for row in p)
assert all(set(row['linked_items'].split(','))<=set(want) for row in p)
disp=table('displays')
assert len(disp)==260
for m in disp:
    v=set().union(*(got[i] for i in m['items'].split()))
    assert v==set(m['declarations'].split()) and v
from catalog import render
assert (root/'review/index.html').read_bytes()==render()
print('Offline index agrees with the reviewed source tables.')
print('Links verified',len(main),'numbered',dict(status),'other rows',len(p),'passages',len(disp),'displays')
print('These checks confirm the recorded links. Natural-language equivalence requires separate review.')
