# An Energy Principle for Magnetized Plasmas at Any Amplitude

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25539583](https://doi.org/10.5281/zenodo.25539583)).

The energy principle of 1958 decides whether a magnetized plasma at rest is stable against infinitely small disturbances. The paper asks which plasmas can release energy when they are displaced by any amount. It treats ideal motion: maps of the plasma onto itself that conserve mass, entropy and magnetic flux and can be reached from the identity through a smooth family of such maps.

## What is proved

All main results of the paper are proved from Lean's three standard axioms and Mathlib. No published result is taken as a hypothesis.

1. **Single field lines** (equation (6), Theorem 2). Let the region be bounded, or have a bounded cell if it is periodic, and let almost every point lie on a field line that closes or ends on walls that hold it. Then the energy change under any such map is the sum of the energy changes of the single lines. If no single line can lower its energy in the undisturbed total pressure, no ideal motion can release energy. Under the same conditions on region and lines, the energy that can be released is at most the integral of what the single lines can release.
2. **Straight fields** (Theorem 3). In a layer whose total pressure, density and potential depend on the height only, with a vertical field that the plates hold or a horizontal field of one direction, the criterion is also necessary. Where it fails, lower states can be reached over arbitrarily small energy barriers.
3. **Atmospheres in a horizontal field** (Theorem 4, Corollary 6, Proposition 7). A test on all pairs of heights, the critical thickness of the isothermal atmosphere, its linear stability for $`\gamma \ge 1 + b`$, and a length such that for every longer period of the field lines ideal motion can bring the isothermal atmosphere without an upper plate to a state of lower energy.
4. **Convection in a vertical field** (Propositions 8 and 10). A layer that is linearly stable for $`B^2 \ge 47/20`$, has states of lower energy for $`B^2 \le 141/40`$, and is an absolute minimum for $`B^2 \ge 13/2`$.
5. **Curved and sheared fields** (Theorems 11, 12, 13 and 16, Corollary 17, Propositions 15 and 18). A test on pairs of points, the theorem on shortest field lines, the limit of half a turn for flux ropes, thin ropes with any number of turns, a bound by the travel time of Alfvén waves, and an example in which a single line could lower its energy but the plasma cannot.

The numerical parts of the paper (tables, simulations and figures) are not formalized. The guide in the folder `lean` lists some other parts that are not formalized.

## What is compared

A program, `lake comparator`, checks that the library proves exactly the statements in `lean/RegistryChallenge.lean`. This file has the definitions and 29 theorems, which we call the compared theorems. It imports Mathlib only. The library `lean/PlasmaEnergy` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
