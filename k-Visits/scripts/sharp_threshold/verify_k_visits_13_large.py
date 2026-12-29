"""Recompute the nine-period scheduling boxes from words and balanced trees."""
import gzip
import json
import subprocess
import tempfile
from pathlib import Path

from verify_k_visits_30 import require

HERE = Path(__file__).resolve().parent
DATA = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
GRID = 32
STEPS = (1, 2, 4, 8, 16, 32)


def cyclic_gap_rows(word):
    require(set(word) == set("ABCDEFGHI"), "nine-letter cycle")
    length = len(word)
    for label in "ABCDEFGHI":
        dates = [i for i, char in enumerate(word) if char == label]
        count = len(dates)
        yield [max(((i + h) // count) * length + dates[(i + h) % count] - dates[i]
                   for i in range(count)) for h in STEPS]


def balanced_gap_rows(tree):
    if type(tree) is int:
        require(1 <= tree <= 9, "round-robin group size")
        return [[h * tree for h in STEPS]] * tree
    require(isinstance(tree, list) and len(tree) == 4, "balanced tree node")
    u, v, left, right = tree
    require(type(u) is int and type(v) is int and 0 < u < v, "balanced split rate")
    rows = []
    for count, child in ((u, left), (v - u, right)):
        for row in balanced_gap_rows(child):
            rows.append([(v * gap + count - 1) // count for gap in row])
    return rows


def grid_box(record):
    if record.startswith("["):
        rows = balanced_gap_rows(json.loads(record))
    else:
        rows = list(cyclic_gap_rows(record))
    require(len(rows) == 9, "one gap row for each folded task")
    coordinates = []
    for row in rows:
        # A real p may use g <= max(13, ceil(h*p)) for a leaf at depth log2(h).
        # At depth five use the stronger g <= 32*p, which handles all deeper leaves.
        threshold = (GRID * row[-1] + STEPS[-1] - 1) // STEPS[-1]
        for h, gap in zip(STEPS[:-1], row[:-1]):
            if gap > 13:
                threshold = max(threshold, GRID * (gap - 1) // h + 1)
        coordinates.append(threshold)
    return sorted(coordinates)


def verify_large():
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "check-high-minimum"
        subprocess.run(["c++", "-O3", "-std=c++17", str(HERE / "check_k_visits_13_grid.cpp"),
                        "-o", str(binary)], check=True)
        with gzip.open(DATA / "k_visits_13_large.txt.gz", "rt", encoding="ascii") as certificate:
            boxes = [" ".join(map(str, grid_box(line.strip()))) for line in certificate]
        subprocess.run([str(binary)], input="\n".join(boxes) + "\n", text=True, check=True)


if __name__ == "__main__":
    verify_large()
