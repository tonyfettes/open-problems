# Initially unavailable dates (positive offsets)

[3-Visits overview](../../README.md)

These notes study three-visit scheduling when the first $C$ days are unavailable, under the offset density budget $\rho + C/(2a) \le 1$ and rank conditions. The general offset statement remains open.

- [Offset obstructions](offset_obstructions.md) disprove a weakened induction with an unavailable initial segment.
- [Offset packet reduction](offset_packet.md) reduces a class of offset instances to ordinary density one on fewer tasks. [Checks](../../scripts/offsets/check_offset_packet.py)
- [Partial second round](offset_extension.md) excludes $C \ge 39a/40$ in a fewest-task counterexample over all offsets. [Checks](../../scripts/offsets/check_offset_extension.py)
- [Independent box verification through 21 tasks](offset_finite.md) covers positive offsets through 21 tasks. [Generator](../../scripts/offsets/generate_offset.cpp) · [Verifier](../../scripts/offsets/verify_offset.py)
