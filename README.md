# An Energy Principle for Magnetized Plasmas at Any Amplitude

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/TCHGN.JHTPD  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567467  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25539582

## Abstract

The energy principle of 1958 decides whether a magnetized plasma at rest is stable against infinitely small disturbances. It cannot tell whether a plasma that passes this test can still release energy when it is displaced far enough, a question raised by solar flares and by edge eruptions in fusion devices. We derive a criterion for displacements of any size in ideal magnetohydrodynamics. If the field lines close or end on conducting walls, the energy change is exactly a sum over single field lines, each with its own energy in the undisturbed total pressure. If no single line can lower its energy, no ideal motion of any size can release energy. For a layer whose field has one direction, vertical or horizontal, the criterion is exact, necessary as well as sufficient. For an atmosphere in such a horizontal field it extends Newcomb's criterion of 1961 from neighbouring heights to every pair of heights. The extended criterion is sufficient for lines of any length, and necessary if the lines are long enough. It shows that atmospheres which are linearly stable at every wavelength can still be displaced to states of lower energy. In a vertical field, stability at every amplitude can take more than 1.5 times the magnetic energy that linear stability takes. In axisymmetric simulations of a layer between the two limits weak kicks come back, while stronger ones release energy. For sheared fields anchored at both ends, as in the solar corona, we prove that a force-free field has the least magnetic energy for its boundary flux and footpoint connections if every field line is a shortest path between its ends, with length weighted by the field strength. It follows that a cylindrical force-free flux rope, uniform along its axis and tied at both ends of a rigid cylinder, with a twist whose magnitude does not increase outward, cannot release magnetic energy by any ideal motion, however large, if its field lines make at most half a turn.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/main/lean . All main results (Theorems 2, 3, 4, 11, 12, 13 and 16, Corollaries 6 and 17, and Propositions 7, 8, 10, 15 and 18) are proved, and also equation (6) and the linear stability of the isothermal atmosphere for γ ≥ 1+b (Section 4.2). No step of this paper and no result of the literature is assumed, and only Lean's three standard axioms are used. The statements, 29 theorems, are checked with lake comparator using nanoda 0.4.32. Not formalized: Remark 5, Newcomb's criterion in a general atmosphere, linear instability with the length (14), equations (17) and (21), the example (36), that every field which ideal motion can reach has the same connections (Section 6.2), the rope of Section 6.3 that is continued by a potential field, the tables and the simulations. The guide in the repository has the full list.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000185&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_energy_principle_magnetized_plasmas/

## Contents

- `paper/energy_principle_magnetized_plasmas_v2.pdf`: the paper (v2, 26 pages).
- `paper/energy_principle_magnetized_plasmas_v2.tex`: its LaTeX source.
- `paper/figures/fig_horizontal.pdf, paper/figures/fig_dynamics.pdf, paper/figures/fig_rope.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 18:41:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981208** (`2026-12-22 18:52:35 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:54:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
