"""Check all listed file digests and bind the reference log to the Lean sources.

Run from the unpacked project before regenerating any files. The manifest
describes this distribution. Extra files such as user designs are ignored.
It does not authenticate the origin of the archive or rerun a proof.
"""

import re
import sys
from hashlib import sha256
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]


def verify_list(name):
    seen = set()
    for row in (ROOT / name).read_text(encoding="utf-8-sig").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([-a-zA-Z0-9_./]+)", row)
        if not match:
            raise ValueError("Invalid manifest record in " + name)
        digest, rel = match.groups()
        path = PurePosixPath(rel)
        target = (ROOT / path).resolve()
        if (
            path.is_absolute()
            or path.as_posix() != rel
            or ".." in path.parts
            or not target.is_relative_to(ROOT)
            or rel in seen
            or not target.is_file()
        ):
            raise ValueError(f"Missing, repeated or invalid path: {rel}")
        if sha256(target.read_bytes()).hexdigest() != digest:
            raise ValueError("Changed file: " + rel)
        seen.add(rel)
    if not seen:
        raise ValueError("Empty manifest")
    print(f"PASS {len(seen)} files in {name}")
    return seen


def reference():
    files = verify_list("SHA256SUMS.txt")
    sources = verify_list("evidence/source-sha256.txt")
    expected = {p for p in files if p.endswith(".lean")}
    log = (ROOT / "evidence/full.txt").read_text(encoding="utf-8")
    seq = re.findall(r"^\[(\d+)/(\d+)\] (\w+)$", log, re.MULTILINE)
    n = len(sources)
    if (
        sources != expected
        or {name + ".lean" for _, _, name in seq} != expected
        or [int(i) for i, _, _ in seq] != list(range(1, n + 1))
        or any(int(count) != n for _, count, _ in seq)
        or not re.search(rf"^PASS {n} modules, [\d.]+ s\.\s*\Z", log, re.MULTILINE)
    ):
        raise ValueError("Lean source list and reference log disagree")
    audited = set()
    for title in ["audit", "size-audit", "curve-audit"]:
        checks = (ROOT / "evidence" / (title + ".txt")).read_text(encoding="utf-8")
        if checks.rstrip() not in log:
            raise ValueError(f"Reference audit absent from the full log: {title}")
        group = re.findall(
            r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", checks, re.MULTILINE
        )
        if not group or len(set(group)) != len(group) or audited.intersection(group):
            raise ValueError(f"Empty or repeated declarations: {title}")
        audited.update(group)
    if len(audited) != 114 or log.count("Audit passed") != 3:
        raise ValueError("Incomplete declaration list")
    print(f"PASS reference log covers {n} modules and {len(audited)} audited declarations")


if __name__ == "__main__":
    try:
        reference()
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
