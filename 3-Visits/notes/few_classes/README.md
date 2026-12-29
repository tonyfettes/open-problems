# Few distinct deadline classes (two and three classes)

[3-Visits overview](../../README.md)

For arbitrary multiplicities and deadline ratios, density one is completely settled for up to three distinct deadline values.

- [Exact test for two arbitrary deadline classes](two_classes.md) gives both necessity and a periodic construction, even above density one. [Verification](../../scripts/few_classes/check_two_classes.py)
- [Density one for at most three classes](three_classes.md) proves feasibility for every minimum and arbitrary multiplicities. [Constructor and checks](../../scripts/few_classes/check_three_classes.py)
- [Assigning dates to tasks of the same deadline](class_dates.md) proves the window inequalities underlying class-based constructions. [Verification](../../scripts/few_classes/check_class_dates.cpp)
