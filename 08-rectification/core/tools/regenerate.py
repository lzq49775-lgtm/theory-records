"""Rebuild the six data-heavy Lean files and compare them with the originals.

The fresh output directory is under tmp/. Run from the project root with
python tools/regenerate.py. No Lean or optimisation dependency is used.
"""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import emit_ladder
import emit_cubic
import emit_grid
from verify import require

ROOT=Path(__file__).resolve().parents[1]


def run(folder):
    for title in ("Critical","Equal"):
        emit_grid.leanout(title,out_dir=folder)
        emit_ladder.lean(title,out_dir=folder)
        emit_cubic.generate(title.lower(),out_dir=folder)
        for part in ("Table","Ladder","Cubic"):
            name=title+part+".lean"
            original=(ROOT/name).read_bytes()
            fresh=(folder/name).read_bytes()
            require(fresh==original,"different bytes in "+name)
            print(name,sha256(fresh).hexdigest(),"identical")
    print("PASS regenerated all six files")


if __name__=="__main__":
    (ROOT/"tmp").mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="regen-",dir=ROOT/"tmp") as tmp:
        run(Path(tmp))

