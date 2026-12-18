"""Build from source, with no project .olean on search path. Python 3.10+."""
import public_tree
import sys, re, subprocess as sp, tempfile, hashlib, os, json, shutil, concurrent.futures as cf
from pathlib import Path
if not __debug__:raise RuntimeError('python -O is not supported')
root=Path(__file__).resolve().parents[1]
os.chdir(root)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
log=root/'logs'/('rebuild-'+(sys.argv[1] if len(sys.argv)>1 else 'local'))
log.mkdir(exist_ok=True,parents=True)
env=os.environ.copy()
cache=Path(os.getenv('MATHLIB_ROOT',Path.home()/'.cache/rsforest-lean419/mathlib4-4.19.0'))
if cache.is_dir():
    tool=cache.parent/'lean-4.19.0-linux/bin'
    if tool.is_dir():env['PATH']=str(tool)+':'+env['PATH']
    assert (cache/'lean-toolchain').read_text().strip()==Path('lean-toolchain').read_text().strip()
    assert digest(cache/'lake-manifest.json')==digest(Path('scripts/mathlib-manifest.json'))
    deps=json.loads((cache/'lake-manifest.json').read_text())['packages']
    libs=[cache]+[cache/'.lake/packages'/p['name'] for p in deps]
    libpaths=[str(x/'.lake/build/lib/lean') for x in libs if (x/'.lake/build/lib/lean').is_dir()]
else:
    paths=sp.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip().split(':')
    libpaths=[str(Path(x).resolve()) for x in paths if '/.lake/packages/' in str(Path(x).resolve())]
assert libpaths
if not cache.is_dir():cache=root/'.lake/packages/mathlib'
pub=public_tree.verify(cache)
(log/'source_lock.json').write_text(json.dumps(pub,indent=2))
for base in libpaths:
    assert not (Path(base)/'Information.olean').exists()
    assert not (Path(base)/'Information').exists()
ver=sp.check_output(['lean','--version'],env=env,text=True).strip()
assert '4.19.0' in ver and '6caaee8' in ver,ver
with tempfile.TemporaryDirectory(prefix='information-clean-') as temp:
    tmp=Path(temp)
    env['LEAN_PATH']=':'.join([str(tmp/'out')]+libpaths)
    (tmp/'out/Information').mkdir(parents=True)
    (tmp/'Information').mkdir()
    files=sorted(Path('Information').glob('*.lean'))+[Path('Information.lean')]
    assert set(Path('Information').rglob('*.lean'))==set(files[:-1])
    assert list(root.glob('*.lean'))==[root/'Information.lean']
    assert len(files)>1
    data={str(f)[:-5].replace('/','.'):f for f in files}
    deps={}
    hashes={}
    for name,f in data.items():
        s=f.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|implemented_by|extern|elab|run_cmd|initialize|partial|implementedBy|nativeDecide|macro|syntax)\b",s),f
        deps[name]=set(re.findall(r'^import (Information\.[A-Za-z0-9_]+)',s,re.M))
        shutil.copyfile(f,tmp/f)
        hashes[str(f)]=digest(tmp/f)
    assert deps['Information']==set(data)-{'Information'},'entry point stale'
    shutil.copyfile('scripts/Audit.lean',tmp/'Audit.lean')
    def build(name):
        f=data[name]
        proc=sp.run(['lean','-j2','-o','out/'+str(f.with_suffix('.olean')),str(f)],cwd=tmp,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
        (log/(name+'.log')).write_bytes(proc.stdout)
        if proc.returncode:print(proc.stdout.decode()[-2800:],flush=True)
        proc.check_returncode()
        print('OK',name,hashes[str(f)],flush=True)
    print(ver,flush=True)
    done=set()
    with cf.ThreadPoolExecutor(max_workers=int(os.getenv('JOBS','3'))) as pool:
        busy={}
        while len(done)<len(data):
            for name in data:
                if name not in done and name not in busy.values() and deps[name]<=done:
                    busy[pool.submit(build,name)]=name
            assert busy, 'cycle or missing module'
            for fut in cf.wait(busy,return_when=cf.FIRST_COMPLETED).done:
                fut.result();done.add(busy.pop(fut))
    proc=sp.run(['lean','-j2','Audit.lean'],cwd=tmp,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    (log/'Audit.log').write_text(proc.stdout)
    if proc.returncode:print(proc.stdout[-1800:])
    proc.check_returncode()
    mods=set(re.findall('^IMPORT (.+)$',proc.stdout,re.M))
    assert mods==set(data),(mods^set(data))
    libroot=Path(sp.check_output(['lean','--print-prefix'],env=env,text=True).strip())/'lib/lean'
    publicNames=sorted(set(re.findall(r"^EXTERNAL (.+)$",proc.stdout,re.M)))
    external={}
    paths=[Path(b) for b in libpaths]+[libroot]
    for mod in publicNames:
        rel=mod.replace('.','/')+'.olean'
        found=next((p/rel for p in paths if (p/rel).is_file()),None)
        assert found,mod
        external[mod]=digest(found)
    assert external
    (log/'external.json').write_text(json.dumps(external,indent=2))
    audit=tmp/'audit-fast.jsonl'
    recs=[json.loads(s) for s in audit.read_text().splitlines()]
    by_name={}
    for r in recs:
        assert (r['name'],r['module']) not in by_name
        by_name[r['name'],r['module']]=r
        assert not any(mark in r['type'] for mark in ('⋯','…','sorry','?m.'))
    uniq={r['name']: r for r in recs}
    assert all(uniq[r['name']]['type']==r['type'] and uniq[r['name']]['axioms']==r['axioms'] for r in recs)
    ax=set(a for r in recs for a in r['axioms'])
    assert recs and ax<={'Classical.choice','propext','Quot.sound'}
    assert all(digest(Path(f))==h for f,h in hashes.items()),'source changed'
    shutil.copyfile(audit,log/'audit.jsonl')
    result={'toolchain':ver,'lean_sha256':digest(libroot.parent.parent/'bin'/'lean'),'imports':len(external),'public_fingerprint':digest(log/'external.json'),'modules':len(mods),'declarations':len(recs),'distinct_names':len(uniq),'excluded_compiler_helpers':len(re.findall('^UNSAFE_GENERATED ',proc.stdout,re.M)),'axioms':sorted(ax),'hashes':hashes}
    (log/'result.json').write_text(json.dumps(result,indent=2))
    print('PASS',len(mods),len(recs),sorted(ax))
