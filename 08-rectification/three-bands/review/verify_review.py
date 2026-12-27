"""Rebuild the three-band result with the independent checks in a temporary directory.

Python 3.10 or later. Pass --base and --three when using another layout.
The remaining flags (--lean and --packages) match the primary replay.
"""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def first(paths):
    return next((p for p in paths if p.is_dir()), paths[0])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--three", type=Path, default=(
        ROOT.parent if (ROOT.parent / "ThreeSup.lean").is_file()
        else ROOT.parent / "任务1_三温区"))
    cli.add_argument("--base", type=Path)
    cli.add_argument("--packages", type=Path)
    cli.add_argument("--lean", default=shutil.which("lean"))
    opt = cli.parse_args()
    three = opt.three.resolve()
    base = (opt.base or first([three.parent / "core", three.parent / "DiodeBounds"])).resolve()
    if not opt.lean:
        cli.error("Use --lean to supply Lean 4.19.0.")
    if not (base / "NetworkLimit.lean").is_file():
        cli.error("Use --base to point to the original DiodeBounds sources.")
    if not (three / "AuditThree.lean").is_file():
        cli.error("Use --three to point to the three-band supplement.")
    with tempfile.TemporaryDirectory(prefix="three-review-") as work:
        dst = Path(work)
        for file in sorted(three.glob("Three*.lean")):
            shutil.copyfile(file, dst / file.name)
        shutil.copyfile(three / "replay.py", dst / "replay.py")
        core_audit = (three / "AuditThree.lean").read_text(encoding="utf-8-sig")
        extra = []
        head = ""
        for name in ("ThreeOpt", "ThreeFinite"):
            src = ROOT / (name + ".lean")
            if (dst / src.name).exists():
                raise SystemExit("Name collision " + name)
            code = src.read_text(encoding="utf-8-sig")
            extra.extend(x for x in code.splitlines() if x.startswith("#print axioms "))
            shutil.copyfile(src, dst / src.name)
            head += "import " + name + "\n"
        if len(extra) != 4:
            raise SystemExit("Missing audit declarations")
        audit = head + core_audit.rstrip() + "\n" + "\n".join(extra) + "\n"
        (dst / "AuditThree.lean").write_text(audit, encoding="utf8", newline="\n")
        print("Original AuditThree.lean SHA-256",
              hashlib.sha256((three / "AuditThree.lean").read_bytes()).hexdigest(), flush=True)
        print("Temporary audit adds the two independent proof modules and four axiom checks.", flush=True)
        exe = str(Path(opt.lean).resolve()) if Path(opt.lean).is_file() else opt.lean
        command = [sys.executable, "-B", "-S", "-X", "utf8", "replay.py",
                   "--lean", exe, "--base", str(base)]
        if opt.packages:
            command.extend(["--packages", str(opt.packages.resolve())])
        subprocess.run(command, cwd=dst, check=True)


if __name__ == "__main__":
    main()
