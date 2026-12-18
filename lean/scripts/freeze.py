import pathlib,zipfile,os,sys,subprocess,tempfile,hashlib
P=pathlib.Path
root=P(__file__).resolve().parents[1]
os.chdir(root)
out=P('releases');out.mkdir(exist_ok=True)
tag=sys.argv[1]
assert tag.isalnum()
subprocess.run([sys.executable,'scripts/index.py'],check=True)
archive=out/(tag+'.zip')
exclude=set()
if '--checkpoint' in sys.argv:
    for f in P('Information').glob('*.lean'):
        obj=P('.check')/f.with_suffix('.olean')
        if not obj.is_file() or obj.stat().st_mtime<f.stat().st_mtime:
            exclude.add(f)
    changed=True
    while changed:
        before=len(exclude)
        for f in P('Information').glob('*.lean'):
            if any(P(line[7:].strip().replace('.','/')+'.lean') in exclude
                   for line in f.read_text(encoding='utf8').splitlines() if line.startswith('import Information.')):
                exclude.add(f)
        changed=len(exclude)!=before
    print('Pending local modules excluded from checkpoint',sorted(f.stem for f in exclude))
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED) as z:
    for name in ['lean-toolchain','lakefile.toml','lake-manifest.json','Information.lean','Information/*.lean','scripts/*.py','scripts/check.sh','scripts/replay.sh','scripts/Audit.lean','scripts/Direct.lean','scripts/direct.sh','scripts/mathlib-manifest.json','review/*.md','review/*.txt','review/*.tsv','review/index.html','README.md']:
        for f in sorted(P('.').glob(name)):
            if f in exclude:continue
            if f.name=='Information.lean' and exclude:
                z.writestr(str(f),''.join('import Information.'+v.stem+'\n' for v in sorted(P('Information').glob('*.lean')) if v not in exclude))
            else:z.write(f)
print(archive,hashlib.sha256(archive.read_bytes()).hexdigest(),flush=True)
