# Open problems

[2-Visits](2-Visits/README.md) studies finite schedules in which each task runs exactly twice. It includes the density-one theorem, its Agda proof, and an executable schedule construction.

[3-Visits](3-Visits/README.md) asks whether density at most one guarantees a schedule when each task needs exactly three visits. The general case remains open. The notes prove feasibility when the shortest deadline is at most five or when at most six tasks have a deadline different from a common deadline. For $D\ge5$, density one also suffices whenever $D-4$ tasks share deadline $D$, with arbitrarily many other tasks. They also give other feasible classes, necessary conditions on minimal counterexamples, and reproducible certificates.

[k-Visits](k-Visits/README.md) gives the sharp density threshold $5/6+1/(2k-(k\bmod 2))$ for $k\ge16$, with a unique endpoint counterexample up to reordering. The [computer-assisted proof](k-Visits/notes/k_visits_below_30.md) covers this range. The [Agda proof](k-Visits/agda/KVisits.agda) covers $k\ge94$.
