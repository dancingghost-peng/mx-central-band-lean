"""Check the calibrated extension using the already built Lean modules."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "3")
libs = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env["LEAN_PATH"] = os.pathsep.join([tmp, *libs])
    for name in ["ColumnCalibration.lean", "CheckCalibration.lean"]:
        src = here / name
        if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|skipKernelTC)\b", src.read_text(encoding="utf-8")):
            raise RuntimeError("Unexpected proof shortcut in " + name)
        shutil.copyfile(src, work / name)
    for args in [["--version"], ["-o", "ColumnCalibration.olean", "ColumnCalibration.lean"],
                 ["--run", "CheckCalibration.lean"]]:
        subprocess.run([str(lean), *args], cwd=work, env=env, check=True)
