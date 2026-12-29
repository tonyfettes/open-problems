"""Shared crossing and absorption checks for quotas 11 through 13."""
from fractions import Fraction
import json
from pathlib import Path

from verify_k_visits_14_five import ABSORPTION_ROOTS
from verify_k_visits_15 import prefixes
from verify_k_visits_30 import classify, require
from verify_k_visits_below_30 import FIVE, FOUR, check_crossings, cyclic_gaps, target


def load_certificate(quota):
    return json.loads((Path(__file__).resolve().parents[2] / "data" / "sharp_threshold" / f"k_visits_{quota}_min5.json").read_text())


def verify_prefixes(quota, data, *, seven_vectors=(), check_eight=None):
    require((check_eight is not None) == (quota == 11), "eight-task check for quota eleven")
    cap = target(quota)
    require(cap - Fraction(1, 28) < FOUR, "bounded prefix potential")
    cycles = load_certificate(15)["cycles"]
    for n in range(6, 10):
        words = cycles[str(n)]
        if quota == 11:
            words = words + data["cycles"].get(str(n), [])
        vectors = [cyclic_gaps(word, n) for word in words]
        if n == 7:
            vectors.extend(seven_vectors)
        check_crossings(n, vectors, cap=cap, threshold=FIVE, limit=28,
                        minimum=7 if n == 9 else 5, fix_minimum=False)
        if n == 8 and check_eight is not None:
            check_eight(vectors, cap=cap, threshold=FIVE, limit=83)

    roots = prefixes(data["roots"])
    require(roots.keys() == ABSORPTION_ROOTS, "minimum-five absorption roots")
    bounds = dict.fromkeys((1, 4, 5), target(quota + 1))
    for root, tree in roots.items():
        classify(prefixes(tree), cap=cap, quota=quota, bounds=bounds,
                 root=root, lower=root[-1])
