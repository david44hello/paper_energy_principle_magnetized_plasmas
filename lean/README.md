<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000185](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000185&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_energy_principle_magnetized_plasmas/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: An Energy Principle for Magnetized Plasmas at Any Amplitude

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas).

This folder proves the main results of the paper: Theorems 2, 3, 4, 11, 12, 13 and 16, Corollaries 6 and 17, and Propositions 7, 8, 10, 15 and 18. Two more statements that the abstract uses are included: equation (6), the energy change as a sum over the field lines, and the linear stability of the isothermal atmosphere (Section 4.2). Together they are 29 theorems in Lean, because several results have more than one part.

- **Nothing is assumed.** No theorem has a published result or a step of the paper as a hypothesis. The hypotheses are the conditions of the paper: the plasma is in equilibrium, the gas has the stated properties, and so on. One condition is more precise than in the paper: the first part of Theorem 12 asks for a piecewise smooth wall.
- All proofs use only Lean's three standard axioms.
- The one file with open proofs is `RegistryChallenge.lean`. It states the 29 compared theorems for an independent check with `lake comparator`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
