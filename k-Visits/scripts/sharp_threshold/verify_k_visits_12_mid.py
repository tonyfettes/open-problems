"""Replay the bounded periodic theorem for integer deadlines from 11 through 132."""
import gzip
import json
from pathlib import Path
import subprocess
import tempfile

from verify_k_visits_13_large import balanced_gap_rows, cyclic_gap_rows
from verify_k_visits_30 import require

HERE = Path(__file__).resolve().parent
DATA = Path(__file__).resolve().parents[2] / "data" / "sharp_threshold"
GRID = 16
MAXIMUM = 132


def bounded_box(record):
    rows = balanced_gap_rows(json.loads(record)) if record.startswith("[") else list(cyclic_gap_rows(record))
    require(len(rows) == 9, "one gap row for each folded task")
    coordinates = []
    for row in rows:
        bound = 0
        for h, gap in zip((1, 2, 4, 8, 16), row):
            if gap > 11:
                bound = max(bound, GRID * min(MAXIMUM, gap - 1) // h + 1)
        coordinates.append(bound)
    return sorted(coordinates)


def verify_bounded_minimum():
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / "check-bounded-minimum"
        subprocess.run(["c++", "-O3", "-std=c++17", str(HERE / "check_k_visits_13_grid.cpp"),
                        "-o", str(binary)], check=True)
        boxes = set()
        for name in ("k_visits_13_large.txt.gz", "k_visits_12_bounded.txt.gz"):
            with gzip.open(DATA / name, "rt", encoding="ascii") as source:
                for line in source:
                    box = tuple(bounded_box(line.strip()))
                    if box[-1] <= 18 * GRID:
                        boxes.add(box)
        text = "".join(" ".join(map(str, box)) + "\n" for box in sorted(boxes))
        subprocess.run([str(binary), "--bounded-132"], input=text, text=True, check=True)


if __name__ == "__main__":
    verify_bounded_minimum()
