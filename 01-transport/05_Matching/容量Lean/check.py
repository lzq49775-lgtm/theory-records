"""Offline rebuild for the Tilt capacity proofs. Python 3.10+, Lean/Mathlib v4.19.0.

Adapted in part from the adjacent peeling project's check.py procedure.
Pass --log to refresh verification.txt only after a clean audit.
"""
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
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BLOCKED = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b")
LEVELS = (
    ("TiltBase",), ("TiltStar",), ("TiltLoss",), ("TiltRecover",), ("TiltCost",),
    ("TiltTop",), ("TiltFlow",), ("TiltMain",), ("TiltRows",), ("TiltRatio",), ("TiltSigned",),
)
REQUIRED = {
    "Tilt.choose_knot", "Tilt.choose", "Tilt.z_lower", "Tilt.from_packing", "Tilt.recover",
    "Tilt.pack", "Tilt.quota_pos", "Tilt.to_integer", "Tilt.extra_limit", "Tilt.actual_cost",
    "Tilt.block_bound", "Tilt.combine", "Tilt.formula", "Tilt.approximation", "Tilt.numeric",
    "Tilt.unpack",
}


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def check(log):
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
    require(set(modules) == {p.stem for p in HERE.glob("*.lean")}, "Check local source list")
    sources = {mod: (HERE / (mod + ".lean")).read_bytes() for mod in modules}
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
            decls = ["Tilt." + n for n in re.findall(r"^theorem (\S+)", text, re.M)]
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
        for mod in modules:
            decls, result = compile_module(mod)
            require(not checked.intersection(decls), "Repeated theorem name")
            checked.update(decls)
            report(result)
        require(REQUIRED <= checked, f"Missing key results: {REQUIRED - checked}")
        for mod, data in sources.items():
            require(data == (HERE / (mod + ".lean")).read_bytes(), "Source changed during build")
    report(f"\nPASS. {len(checked)} theorem declarations in {len(modules)} Lean sources.")
    report("Only propext, Classical.choice, Quot.sound allowed.")
    if log:
        (HERE / "verification.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", action="store_true")
    args = parser.parse_args()
    check(args.log)
