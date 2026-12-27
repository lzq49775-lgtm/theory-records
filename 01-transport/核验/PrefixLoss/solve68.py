"""Keep the cheaper exact PFCT-S solution returned by the original bases 6 and 8."""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / '05_Matching'))
from pfct import solve


def solve68(a, b, f):
    a, b, f = tuple(a), tuple(b), tuple(f)
    return min((solve(a, b, f, base=q) for q in (6, 8)), key=lambda x: x[0])


if __name__ == '__main__':
    value, flow = solve68([3, 2], [1, 2, 2], [7, 1])
    print("cost", value)
    for row in flow:
        print(*row)
