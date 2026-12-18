import json,pathlib
p=pathlib.Path
m=json.loads(p('scripts/mathlib-manifest.json').read_text())
m['name']='information'
for k in m['packages']:k['inherited']=True
r="c44e0c8ee63ca166450922a373c7409c5d26b00b"
m['packages'].append(dict(url="https://github.com/leanprover-community/mathlib4.git",type="git",subDir=None,scope="",rev=r,name="mathlib",manifestFile="lake-manifest.json",inputRev=r,inherited=False,configFile="lakefile.lean"))
p('lake-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
