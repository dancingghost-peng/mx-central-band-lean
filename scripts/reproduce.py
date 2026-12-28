"""Rebuild with Lake, verify the endpoints and run project kernel replay."""
import argparse
import os
import sys
import subprocess
import re
from check import ROOT,check,require

def run(*cmd, capture=False):
    print("+",*cmd,flush=True)
    return subprocess.run(cmd,cwd=ROOT,check=True,encoding="utf-8",errors="replace",
                          stdout=subprocess.PIPE if capture else None).stdout

def verify():
    for file,target in [("Audit96","MX96.mx_zero"),("DirectGap","MXRelease.mx_zero")]:
        result=run("lake","env","lean","-R","src","src/"+file+".lean",capture=True)
        print(result,flush=True)
        match=re.search(r"^'"+re.escape(target)+r"' depends on axioms: \[(.*)\]",result,re.M)
        require(match and set(match.group(1).split(", ")) <=
                {"propext","Classical.choice","Quot.sound"},target+" axiom list")
        typ=result.split("\n"+target+" ")[-1]
        for tag in ("MX90.DeligneStatement","MX90.Satake","MX96.BK14","MX96.BK19","MX96.KI",
                    "MX96.DrReal","Weil42","MX96.Tail","MX90.Large","MX90.Walfisz","MX83.Positive83",
                    "MX90.IntervalBT","MX89.PV","MX89.HB","MX.original","Tendsto",
                    "MX95.Fourth" if file=="Audit96" else "MXRelease.CuspGap"):
            require(tag in typ,target+" missing "+tag)
        require("sorryAx" not in result and "MX90.Articles" not in typ,target+" unexpected dependency")
        if file=="DirectGap":
            require("MX95.Fourth" not in typ,"Direct gap route still requires Fourth")
    run("lake","env","lean","--run","scripts/Replay.lean")

if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    ap=argparse.ArgumentParser()
    ap.add_argument("--no-cache",action="store_true",help="Skip mathlib cache download")
    ap.add_argument("--verify-only",action="store_true",help="Use an existing Lake build")
    args=ap.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS","3")
    check()
    run("lake","env","lean","--version")
    if not args.verify_only:
        if not args.no_cache:
            run("lake","exe","cache","get")
        run("lake","build","MX")
    verify()
