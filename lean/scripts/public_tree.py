"""Verify the public mathlib source tree against git object IDs at the pinned revision."""
from pathlib import Path
import hashlib,json,sys,os
P=Path
root=P(__file__).resolve().parents[1]
pinned="c44e0c8ee63ca166450922a373c7409c5d26b00b"
tag=json.loads((root/'lake-manifest.json').read_bytes())
assert [r['rev'] for r in tag['packages'] if r['name']=='mathlib']==[pinned]
check={
  "Mathlib.lean":"7da2ef28a9dbbf7885df37053393bec99d5f6bb0",
  "Mathlib":"fcb1136a719a6be0b2c84d9898c29beb05954716",
  "lake-manifest.json":"92a8049abc1f1b43ae2b4a6605616034f0dd2682",
  "lakefile.lean":"e359269b626de84e14450a251710eb9c83df54a7",
  "lean-toolchain":"7aca1d8a939cc24c413eddd793671cdce7070b74"}
def obj(kind,data):
    return hashlib.sha1(kind+b' '+str(len(data)).encode()+b'\0'+data).digest()
def calc(path):
    if path.is_symlink():return b'120000',obj(b'blob',os.readlink(path).encode())
    if path.is_file():return (b'100755' if path.stat().st_mode&0o111 else b'100644'),obj(b'blob',path.read_bytes())
    parts=[]
    for child in sorted(path.iterdir(),key=lambda c:(c.name+('/' if c.is_dir() else '')).encode()):
        mode,h=calc(child)
        parts.append(mode+b' '+child.name.encode()+b'\0'+h)
    return b'40000',obj(b'tree',b''.join(parts))
def verify(cache):
    actual={k:calc(cache/k)[1].hex() for k in check}
    assert actual==check,actual
    return {'mathlib':pinned,'gitObjects':actual}
if __name__=='__main__':
    print(json.dumps(verify(P(sys.argv[1])),indent=2))
