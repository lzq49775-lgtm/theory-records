"""Offline rebuild of peeling and deterministic rounding. Python 3.10+, Lean/Mathlib v4.19.0.

Adapted in part from the adjacent 消边Lean project's check.py procedure.
Pass --log to refresh verification.txt only after a clean audit.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PEEL = HERE.parent / "消边Lean"

MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BLOCKED = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b")
LEVELS = (
    ("PeelCore", "FixProduct"),
    ("PeelDegree", "PeelRun", "PeelChance"),
    ("PeelRank", "PeelNet", "PeelExtend"),
    ("PeelCompress", "PeelBound"),
    ("PeelSlack", "FixSupport"),
    ("PeelMain", "FixAffine"),
    ("PeelJoin", "PeelColor", "FixPalette"),
    ("PeelLocal", "FixRegular", "FixRound"),
    ("FixBlocks", "FixIndependent", "FixHalf"),
    ("FixSeed",),
    ("FixToss",),
    ("FixBuild",),
    ("FixBridge",),
    ("FixCombined",),
    ("FixTight", "FixRemainder"),
    ("FixSigned",),
)
REQUIRED = {
    "Peel.closed_mass", "Peel.batch_size", "Peel.high_cost", "Peel.high_count",
    "Peel.stop", "Peel.two_rounds", "Peel.packing", "Peel.residual_core", "Peel.costs",
    "Peel.basis_compress", "Peel.compress", "Peel.decompose", "Peel.structural",
    "Peel.Assigned.available", "Peel.OrderOK.extend", "Peel.from_small",
    "Peel.OrderOK.schedule", "Peel.locality",
    "Fixing.agree", "Fixing.affine", "Fixing.linearize", "Fixing.single_class",
    "Fixing.all_classes", "Fixing.round_match", "Fixing.partition", "Fixing.seed",
    "Fixing.build", "Fixing.Sim.read_bounds", "Fixing.from_small", "Fixing.core_half",
    "Fixing.layered3", "Fixing.simulate3", "Fixing.remainder", "Fixing.signed",
    "Fixing.from_six",
}


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def check(jobs, log):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    lines = []

    def report(line):
        print(line, flush=True)
        lines.append(line)

    env = os.environ.copy()
    bundled = Path(env.get("LOCALAPPDATA", "")) / "HeatLean419/lean-4.19.0-windows/bin/lean.exe"
    lean = env.get("LEAN") or (str(bundled) if bundled.is_file() else shutil.which("lean"))
    require(lean, "Set LEAN to the absolute executable path for Lean 4.19.0")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    require(mathlib["rev"] == MATHLIB, "Unexpected Mathlib revision in lake-manifest.json")
    report("Mathlib manifest " + MATHLIB)
    packages = ROOT / ".lake/packages"
    if (packages / "mathlib/.git").exists() and shutil.which("git"):
        actual = subprocess.check_output(
            ["git", "-C", str(packages / "mathlib"), "rev-parse", "HEAD"], text=True
        ).strip()
        require(actual == MATHLIB, "Unexpected local Mathlib checkout")
        report("Mathlib checkout " + actual)
    libs = [str(p) for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    require(libs, "No precompiled libraries found in .lake/packages")
    modules = [mod for level in LEVELS for mod in level]
    def source(mod):
        return (PEEL if mod.startswith("Peel") else HERE) / (mod + ".lean")
    require({mod for mod in modules if mod.startswith("Fix")} ==
            {p.stem for p in HERE.glob("*.lean")}, "Check local source list")
    sources = {mod: source(mod).read_bytes() for mod in modules}
    report("check.py SHA-256 " + hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    with TemporaryDirectory(dir=HERE, prefix="rebuild-") as space:
        env["LEAN_PATH"] = os.pathsep.join([space, *libs])
        env["TMP"] = env["TEMP"] = env["TMPDIR"] = space

        def run(*args):
            proc = subprocess.run([lean, *args], cwd=space, env=env, text=True, encoding="utf-8",
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(proc.returncode == 0, "Lean failed\n" + proc.stdout)
            return proc.stdout.strip()

        version = run("--version")
        report(version)
        require("version 4.19.0," in version, "Lean 4.19.0 is required")
        report("Cold rebuild from local Lean sources with an appended #print axioms per theorem.")
        report("Flags -j2 -DwarningAsError=true. No project-local olean used as initial input.")

        def compile_module(mod):
            name = mod + ".lean"
            src = sources[mod]
            text = src.decode("utf-8-sig")
            require(not BLOCKED.search(text), "Forbidden token in " + name)
            ns = "Peel." if mod.startswith("Peel") else "Fixing."
            decls = [ns + n for n in re.findall(r"^theorem (\S+)", text, re.M)]
            require(decls, "No theorem declarations in " + name)
            audit = "".join("#print axioms " + n + "\n" for n in decls)
            (Path(space) / name).write_bytes(src + b"\n" + audit.encode("utf-8"))
            out = run("-j2", "-DwarningAsError=true", "-o", mod + ".olean", name)
            entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                                 r"does not depend on any axioms)", out)
            require([n for n, _ in entries] == decls, "Incomplete axiom check in " + name + "\n" + out)
            for n, assumptions in entries:
                used = {a.strip() for a in assumptions.split(",") if a.strip()}
                require(used <= ALLOWED, f"Unexpected axiom in {n}: {used - ALLOWED}")
            return decls, "\n" + name + " SHA-256 " + hashlib.sha256(src).hexdigest() + "\n" + out

        checked = set()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for level in LEVELS:
                for decls, result in pool.map(compile_module, level):
                    require(not checked.intersection(decls), "Repeated theorem name")
                    checked.update(decls)
                    report(result)
        require(REQUIRED <= checked, f"Missing key results: {REQUIRED - checked}")
        for mod, data in sources.items():
            require(data == source(mod).read_bytes(), "Source changed during build")
    report(f"\nPASS. {len(checked)} theorem declarations in {len(modules)} Lean sources.")
    report(f"{sum(n.startswith('Fixing.') for n in checked)} new theorems, "
           f"{sum(n.startswith('Peel.') for n in checked)} prerequisite theorems.")
    report("Only propext, Classical.choice, Quot.sound allowed.")
    if log:
        (HERE / "verification.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", action="store_true")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=2)
    args = parser.parse_args()
    check(args.jobs, args.log)
