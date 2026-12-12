"""Replay the single-three certificate through both inherited layers."""
from fractions import Fraction

from verify_k_visits_12_three import CAP as PREVIOUS, corrected_records, twelve_records
from verify_k_visits_12_three import inherited as truncate_record
from verify_k_visits_30 import classify

CAP = Fraction(37, 42)
QUOTA = 11


def inherited(core, record):
    return truncate_record(core, record, cap=CAP, quota=QUOTA)


def check_single_three(base13, delta12, corrections):
    previous = twelve_records(base13, delta12)
    records = corrected_records(previous, corrections, cap=CAP, quota=QUOTA)
    return classify(records, cap=CAP, quota=QUOTA, bounds={1: PREVIOUS, 4: CAP, 5: CAP})
