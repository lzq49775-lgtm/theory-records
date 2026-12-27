"""Run the Lean kernel serially on all files without reusing any project .olean.

An existing mathlib v4.19.0 cache is required. Run 'lake exe cache get'
in this directory, or use --packages path/to/.lake/packages.  If needed,
pass --lean path/to/lean. Output goes into a fresh folder under tmp/.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
MODULES = "Series Network Barrier Family Pairs Symmetry DoubleGain Trial Witness TwoLaws TwoBand Secants Patch Ceiling Ports CascadeLaw CascadeBand CascadeRates CascadeMain CascadeLinks Cascade Partition Shooting Optimiser Layers CountBands NetworkLimit RodCount ShortChain Markers RodPattern RodField RodSharp Equality Saturation RodNetwork Realise Milestones Loss Shortfall Fewer Debits Summed Deficit HalfBudget Tally Branch ChainCap Cuts ShortRods Staircase Alternation PairCount Plateau SizeAudit Medium Response UnitFlow Thomson Reach Spacing Labels Alternating WideField WideLoad WideCap WideLinks WideSmall WideLong AllBudgets Wide GraphCurve Quintic SmoothCurve JoinRamp Conductivity CurveAudit Smooth SmoothLimit SmoothPairs TrialTable Robust CascadeTable Sharp Triangle GridCell Strip Grid StepCheck Ledger Tiles Bezier Facet SweepGeometry Rim Flanks Advance Border Reject CriticalLadder EqualLadder CriticalTable EqualTable EqualCubic CriticalCubic Results Audit".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def defaults():
    for base in (ROOT, ROOT.parent):
        packages = base / ".lake" / "packages"
        if (packages / "mathlib" / ".lake" / "build" / "lib" / "lean").is_dir():
            return packages
    return ROOT / ".lake" / "packages"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packages", type=Path, default=defaults())
    cli.add_argument("--lean", default=shutil.which("lean"))
    subset = cli.add_mutually_exclusive_group()
    subset.add_argument("--benchmarks", action="store_true",
                        help="base development plus all benchmark certificates and the main audit")
    subset.add_argument("--core", action="store_true",
                     help="only the structural results, through Sharp")
    args = cli.parse_args()
    if not args.lean:
        raise SystemExit("Lean was not found. Pass --lean with the v4.19.0 executable.")
    packages = args.packages.resolve()
    libs = sorted(d.resolve() for d in packages.glob("*/.lake/build/lib/lean") if d.is_dir())
    if not any((d / "Mathlib" / "Data" / "Real" / "Basic.olean").is_file() for d in libs):
        raise SystemExit("No mathlib cache. Run lake exe cache get or use --packages.")
    cfg = dict(os.environ)
    tmp = ROOT / "tmp"
    tmp.mkdir(exist_ok=True)
    folder = Path(tempfile.mkdtemp(prefix="lean-", dir=tmp))
    cfg["LEAN_PATH"] = os.pathsep.join(map(str,[folder]+libs))
    version = subprocess.check_output([args.lean, "--version"], cwd=ROOT, env=cfg,
                                      encoding="utf-8").strip()
    if re.search(r"version 4\.19\.0\b",version) is None:
        raise SystemExit("Expected Lean 4.19.0, found " + version)
    print(version,flush=True)
    print("Output",folder.relative_to(ROOT),flush=True)
    start = time.monotonic()
    mods = MODULES[:MODULES.index("Sharp")+1] if args.core else MODULES
    if args.benchmarks:
        mods = MODULES[:MODULES.index("Debits")] + MODULES[MODULES.index("CurveAudit")+1:]
    for i, name in enumerate(mods, 1):
        src = ROOT / (name + ".lean")
        code = src.read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b",code):
            raise SystemExit(f"Forbidden token in {name}.lean")
        t = time.monotonic()
        print(f"[{i:02d}/{len(mods)}] {name}",flush=True)
        job = subprocess.run([args.lean,"-j1","-o",str(folder/(name+".olean")),src.name],
                             cwd=ROOT,env=cfg,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                             encoding="utf-8",errors="replace")
        (folder/(name+".txt")).write_text(job.stdout,encoding="utf-8")
        if job.stdout:
            print(job.stdout.rstrip(),flush=True)
        if job.returncode or "declaration uses 'sorry'" in job.stdout:
            raise SystemExit("Lean rejected " + name)
        if name in {"Audit", "SizeAudit", "CurveAudit"}:
            found = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]+)\]",job.stdout)
            empty = re.findall(r"'([^'\n]+)' does not depend on any axioms",job.stdout)
            expected = re.findall(r"^#print axioms (\S+)",code,re.MULTILINE)
            actual = [k for k,_ in found] + empty
            if sorted(actual) != sorted("Diode."+k for k in expected) or not expected:
                raise SystemExit("Incomplete axiom audit")
            for _,group in found:
                if not set(u.strip() for u in group.split(",")).issubset(ALLOWED):
                    raise SystemExit("Unexpected axiom dependency: " + group)
            print(f"Audit passed ({len(actual)} theorems, {len(empty)} without axioms).",flush=True)
        print(f"  {time.monotonic()-t:.1f} s",flush=True)
    print(f"PASS {len(mods)} modules, {time.monotonic()-start:.1f} s.",flush=True)


if __name__=="__main__":
    if hasattr(sys.stdout,"reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()

