"""Rebuild locally from clean sources with an existing Lean and Mathlib installation.

The Windows PowerShell reproduction includes leanchecker replay by default.
Pass --replay here for the same extra step. Python >=3.10, standard library.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
MODULES = ("Defs", "Checker", "Counting", "Residue", "Sound", "Reduction",
           "MathBridge", "Sharp", "Finite", "Greedy", "ProductBound", "Barrier", "Main")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean-home", type=Path, help="Lean 4.37.1 distribution root")
    ap.add_argument("--mathlib", type=Path, required=True, help="Mathlib v4.37.1 root")
    ap.add_argument("--replay", action="store_true", help="also run leanchecker")
    args = ap.parse_args()
    env = os.environ.copy()
    exe = ".exe" if os.name == "nt" else ""
    if args.lean_home is not None:
        selected = args.lean_home.resolve() / "bin" / ("lean" + exe)
        if not selected.is_file() or not os.access(selected, os.X_OK):
            raise SystemExit(f"No executable Lean at {selected}. Check --lean-home.")
        lean = str(selected)
        env["PATH"] = str(selected.parent) + os.pathsep + env["PATH"]
    else:
        lean = shutil.which("lean")
        if not lean:
            raise SystemExit("Set --lean-home to the Lean distribution directory.")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], cwd=ROOT,
                                           env=env, text=True).strip())
    bindir = prefix / "bin"
    env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
    ml = args.mathlib.resolve()
    lib = Path(".lake/build/lib/lean")
    if not (ml / lib / "Mathlib/Data/Nat/Prime/Basic.olean").is_file():
        raise SystemExit("Missing Mathlib build. See README.md.")
    paths = [ml / lib] + sorted((ml / ".lake/packages").glob("*/.lake/build/lib/lean"))
    with tempfile.TemporaryDirectory(prefix="suffix-build-") as tmp:
        build = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build] + paths))

        def run(tool, *arguments):
            subprocess.run([str(bindir / (tool + exe)), *arguments],
                           cwd=build, env=env, check=True)

        run("lean", "--version")
        shared = {"darwin": ".dylib", "win32": ".dll"}.get(sys.platform, ".so")
        plugin = build / ("Sieve" + shared)
        for mod in MODULES:
            print("[build]", mod, flush=True)
            shutil.copyfile(ROOT / (mod + ".lean"), build / (mod + ".lean"))
            opts = ["-o", mod + ".olean"]
            if mod in ("Defs", "Checker"):
                opts.extend(["-c", mod + ".c"])
            if mod == "Sharp":
                run("leanc", "-O3", "-shared", "-DLEAN_EXPORTING", "-o", plugin.name,
                    "Defs.c", "Checker.c")
            if mod in ("Sharp", "Finite"):
                opts.append("--plugin=" + str(plugin) + "=initialize_Checker")
            run("lean", *opts, mod + ".lean")

        shutil.copyfile(ROOT / "CompactCheck.c", build / "CompactCheck.c")
        cc = "CompactCheck" + exe
        run("leanc", "-O3", "-std=c11", "-o", cc, "CompactCheck.c")
        subprocess.run([str(build / cc)], cwd=build, env=env, check=True)
        if args.replay:
            run("leanchecker", "-v", *MODULES)
        print("Rebuild PASS", flush=True)


if __name__ == "__main__":
    main()
