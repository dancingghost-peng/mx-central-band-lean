"""Integrity and dependency checks. Standard library only, Python >=3.11."""
from pathlib import Path
import hashlib
import json
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def check():
    names = (ROOT/"scripts/modules.txt").read_text().splitlines()
    external = (ROOT/"scripts/external.txt").read_text().splitlines()
    sources = {p.stem:p for p in (ROOT/"src").glob("*.lean")}
    require(len(set(names)) == len(names) == len(sources) == 1708, "module count")
    require(set(names) == sources.keys(), "unexpected source file(s)")
    require(len(set(n.casefold() for n in names)) == len(names), "case collision")
    hashes = {}
    for line in (ROOT/"scripts/sources.sha256").read_text().splitlines():
        sha, name = line.split("  ")
        require(name not in hashes, name)
        hashes[name] = sha
    require(set(hashes)=={p.name for p in sources.values()}, "hash inventory")
    lake = tomllib.loads((ROOT/"lakefile.toml").read_text())
    require(set(lake["lean_lib"][0]["roots"])==set(names), "Lake roots")
    require((ROOT/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.1", "Lean pin")
    manifest = json.loads((ROOT/"lake-manifest.json").read_text())
    rev = "0df444a360eaa60ab8c11dca51a86af692955474"
    require(lake['require'][0]['rev']==rev and
            next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']==rev, "mathlib pin")
    known=set()
    deps={}
    ext=set()
    for name in names:
        p=sources[name]
        raw=p.read_bytes()
        require(hashlib.sha256(raw).hexdigest()==hashes[p.name],p.name+" digest")
        text=raw.decode("utf-8-sig")
        require(not re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|skipKernelTC)\b",text),p.name+" keyword")
        imports=re.findall(r"^(?:(?:public|private|meta)\s+)?import[ \t]+([\w.]+)",text,re.M)
        deps[name]=set(imports)&sources.keys()
        require(deps[name]<=known, p.name+" import order")
        ext.update(set(imports)-sources.keys())
        known.add(name)
    require(ext==set(external) and all(t.split('.')[0] in ['Mathlib','Batteries'] for t in ext), "external imports")
    reached=set()
    stack=['DirectGap','Audit96']
    while stack:
        n=stack.pop()
        if n not in reached:
            reached.add(n)
            stack.extend(deps[n])
    require(reached==known, "unreachable modules")
    print(f"Verified {len(known)} sources, {len(ext)} direct external imports, pins and dependency closure.")

if __name__=="__main__":
    check()
