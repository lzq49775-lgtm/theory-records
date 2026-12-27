"""Check the bytes of all listed files after obtaining a release."""
from hashlib import sha256
from pathlib import Path

def main():
    root = Path(__file__).resolve().parent
    seen = set()
    for row in (root / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, name = row.split('  ', 1)
        path = root / name
        if (name in seen or path.is_symlink() or not path.resolve().is_relative_to(root)
                or not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest):
            raise SystemExit(f'Check failed for {name}')
        seen.add(name)
    if not seen:
        raise SystemExit('Empty manifest')
    print(f'PASS. {len(seen)} listed files match the manifest.')

if __name__ == '__main__':
    main()
