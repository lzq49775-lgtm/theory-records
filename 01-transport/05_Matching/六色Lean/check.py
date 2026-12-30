"""Rebuild the six-color, mixed rounding, block, and ratio results and its transitive local imports from source, offline.

Default: merge source bodies in dependency order, each in a separate section.
--modules: compile the original modules separately (much slower on Windows).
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
SIB = HERE.parent
DIRS = [HERE, SIB/"容量Lean"/"Joint", SIB/"容量Lean", SIB/"确定化Lean", SIB/"消边Lean"]
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BLOCKED = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b")
IMPORT = re.compile(r"^import\s+([\w.]+)[ \t]*\r?$", re.M)


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def check(modules, log):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    lines = []

    def report(line):
        print(line, flush=True)
        lines.append(line)

    env = os.environ.copy()
    bundled = Path(env.get("LOCALAPPDATA", "")) / "HeatLean419/lean-4.19.0-windows/bin/lean.exe"
    lean = env.get("LEAN") or (str(bundled) if bundled.is_file() else shutil.which("lean"))
    require(lean, "Lean 4.19.0 needed")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    require(mathlib["rev"] == MATHLIB, "Unexpected Mathlib revision")
    report("Mathlib manifest " + MATHLIB)
    packages = ROOT / ".lake/packages"
    if (packages / "mathlib/.git").exists() and shutil.which("git"):
        actual = subprocess.check_output(
            ["git", "-C", str(packages / "mathlib"), "rev-parse", "HEAD"], text=True
        ).strip()
        require(actual == MATHLIB, "Unexpected local Mathlib checkout")
        report("Mathlib checkout " + actual)
    libs = [str(p) for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    require(libs, "No libraries found in .lake/packages")
    report("check.py SHA-256 " + hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    math_imports, sources, bodies, decls, paths = {}, {}, {}, {}, {}

    def visit(mod):
        if mod in sources:
            return
        paths[mod] = next(p for d in DIRS if (p := d / (mod + ".lean")).is_file())
        src = paths[mod].read_bytes()
        text = src.decode("utf-8-sig")
        require(not BLOCKED.search(text), "Forbidden token in " + mod)
        for dep in IMPORT.findall(text):
            if dep.startswith("Mathlib."):
                math_imports[dep] = True
            else:
                visit(dep)
        sources[mod] = src
        bodies[mod] = IMPORT.sub("", text)
        if mod.startswith("Six"):
            namespace = "Six" if mod in ("SixGraph","SixBrooks") else "Peel"
        elif mod == "TransportLink":
            namespace = "Verified"
        else:
            namespace = "Peel" if mod.startswith("Peel") else "Fixing" if mod.startswith("Fix") else "Tilt"
        decls[mod] = [namespace + "." + n for n in re.findall(r"^theorem (\S+)", text, re.M)]
        require(decls[mod], "No theorem declarations in " + mod)
        report(mod + ".lean SHA-256 " + hashlib.sha256(src).hexdigest())

    visit("TransportLink")
    require(set(paths.values()) == {p for d in DIRS for p in d.glob("*.lean")}, "Unused Lean file")
    all_names = [n for names in decls.values() for n in names]
    require(len(set(all_names)) == len(all_names), "Repeated theorem name")
    require({"Six.six","Peel.sixColor","Peel.Seven.no_mixed","Fixing.signed","Tilt.signed_bridge",
             "Tilt.pack","Tilt.actual_cost","Verified.signed_mixed","Verified.rounded_mixed",
             "Verified.mixed_block","Tilt.approximation","Tilt.numeric"} <= set(all_names),
            "Incomplete dependency graph")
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
        report("Flags -j2 -DwarningAsError=true. No project-local olean used as initial input.")

        def build(mod, src, names):
            audit = "".join("#print axioms " + n + "\n" for n in names)
            data = src + b"\n" + audit.encode("utf-8")
            report("Audited " + mod + ".lean SHA-256 " + hashlib.sha256(data).hexdigest())
            (Path(space) / (mod + ".lean")).write_bytes(data)
            out = run("-j2", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean")
            entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                                 r"does not depend on any axioms)", out)
            require([n for n, _ in entries] == names, "Incomplete axiom audit\n" + out)
            for n, assumptions in entries:
                used = {a.strip() for a in assumptions.split(",") if a.strip()}
                require(used <= ALLOWED, f"Unexpected axiom in {n}: {used - ALLOWED}")
            report(out)

        if modules:
            report("Cold rebuild, separate modules.")
            for mod, src in sources.items():
                build(mod, src, decls[mod])
        else:
            report("Cold rebuild, one section per source with imports expanded.")
            merged = "".join("import " + dep + "\n" for dep in math_imports)
            for mod, body in bodies.items():
                merged += "\nsection\n-- " + mod + ".lean\n" + body + "\nend\n"
            build("MergedChain", merged.encode("utf-8"), all_names)
        for mod, data in sources.items():
            require(data == paths[mod].read_bytes(), "Source changed during build: " + mod)
    report(f"PASS. {len(all_names)} theorem declarations in {len(sources)} Lean sources.")
    report("Only propext, Classical.choice, Quot.sound allowed.")
    if log:
        (HERE / "verification.txt").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modules", action="store_true")
    parser.add_argument("--log", action="store_true")
    args = parser.parse_args()
    check(args.modules, args.log)
