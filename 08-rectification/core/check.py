"""Run all exact Python checks, without Lean or a numerical solver.

Use --record only to refresh evidence/*.txt. Each command runs from the
project root in a fresh process with the site-packages directory disabled.
"""

import argparse
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def jobs():
    yield "checks", [["verify.py"]]
    yield "rebuild", [["rebuild.py"]]
    yield "compare", [["tools/compare.py"]]
    yield "robust", [["robust.py"]]
    yield (
        "series",
        [["series.py", f"examples/{f.name}"] for f in sorted((ROOT / "examples").glob("*.json"))],
    )
    yield (
        "budget",
        [
            ["budget.py"],
            ["budget.py", "--n", "10", "--R", "5/2", "--c", "2", "--rods", "10"],
            ["budget.py", "--n", "10", "--R", "5/2", "--c", "2", "--rods", "17"],
        ],
    )
    yield (
        "curve",
        [["curve.py", "--n", str(n), "--curve"] for n in (1, 4, 5, 10)]
        + [["curve.py", "--n", "4", "--rods", "4"]],
    )
    yield "smooth-curve", [["curve.py", "--n", str(n), "--curve", "--smooth"] for n in (4, 5, 10)]
    yield (
        "profiles",
        [
            ["integrals.py", "profiles/linear.json", "--curve"],
            ["integrals.py", "profiles/linear.json", "--rods", "3"],
        ],
    )
    yield "short", [["short.py", "--n", "4", "--rods", str(p)] for p in range(4, 9)]
    yield "cascade", [["cascade.py", "--t", str(t)] for t in [16, 32, 100, 1000, 10000, 100000]]
    yield "tests", [["-m", "unittest", "-v", "test_certificates", "test_designs"]]
    yield "regenerate", [["tools/regenerate.py"]]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--record", action="store_true", help="replace reference logs with new output")
    args = cli.parse_args()
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    env = dict(os.environ, PYTHONUTF8="1")
    env.pop("PYTHONPATH", None)
    for name, items in jobs():
        print(f"Checking {name} ...", flush=True)
        out = []
        for cmd in items:
            result = subprocess.run(
                [sys.executable, "-S", "-B", *cmd],
                check=False,
                env=env,
                cwd=ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                encoding="utf-8",
                errors="replace",
            )
            out.append("$ python -S -B " + " ".join(cmd) + "\n" + result.stdout)
            if result.returncode:
                raise SystemExit("".join(out))
        text = "".join(out)
        print(text.splitlines()[-1], flush=True)
        if args.record:
            folder = ROOT / "evidence"
            folder.mkdir(exist_ok=True)
            (folder / (name + ".txt")).write_text(text, encoding="utf-8", newline="\n")
    print("PASS all exact Python checks. Run replay.py separately for Lean.")


if __name__ == "__main__":
    main()
