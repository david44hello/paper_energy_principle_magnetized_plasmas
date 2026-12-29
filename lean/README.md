<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000185](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000185&version=1).**

**Partial formalization of version 3.** The 29 statements checked for version 2 still apply. They use only Lean's three standard axioms. The new Theorem for all other lines at the end of Section 2 (Appendix G) and the straight-tube calculation in Section 4.2 are not formalized.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | The 29 proved theorems match their stated Lean declarations in `RegistryChallenge.lean`. | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the 29 theorems in its entry | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_energy_principle_magnetized_plasmas/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

# If No Single Magnetic Field Line Can Release Energy, No Ideal Plasma Motion Can, However Large

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas).

Lean proves Theorems 2, 3, 4, 11, 12, 13 and 16, Corollaries 6 and 17, and Propositions 7, 8, 10, 15 and 18. It also proves equation (6), the energy change as a sum over field lines, and linear stability of the isothermal atmosphere for γ ≥ 1 + b in Section 4.2. Several results have more than one part. All 29 compared statements are direct.

The line criterion in this proof requires almost every point to lie on a closed line or a line running from wall to wall. Version 3 extends the minimum criterion by testing finite pieces of the remaining lines with both ends fixed. That extension and the exclusion of energy release by interchanging straight tubes at any amplitude are outside this proof.

The guide and claim map describe the earlier proof. Its example (36) is now example (27). Other omissions include Remark 5, the equivalence of linear stability and the second variation of `F_C` in Section 3, Newcomb's criterion in a general atmosphere, linear instability with the length (14), equations (17) and (21), the claim about preserving connections in Section 6.2, the continuation of the rope by a potential field in Section 6.3, the tables and the simulations.

- No result from the literature, step of the paper's argument or external computer check is assumed. The hypotheses are the stated mathematical conditions. Both the first part of Theorem 12 and its Lean proof require a piecewise smooth wall.
- All proofs use only Lean's three standard axioms.
- The one file with open proofs is `RegistryChallenge.lean`. It states the 29 compared theorems for an independent check with `lake comparator`.

Start with the [proof guide](WHAT_TO_READ.md) and the [claim map](CLAIM_MAP.tsv).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and checks the axiom reports of the declarations in `CLAIM_MAP.tsv`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE) for the terms covering this revision and earlier public files.
