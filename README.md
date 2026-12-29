# If No Single Magnetic Field Line Can Release Energy, No Ideal Plasma Motion Can, However Large

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TCHGN.JHTPD  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25734747  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25539582  
**Hexagon Math:** https://hexagonmath.org/2612.07005

## Abstract

A magnetized plasma can pass the energy principle of 1958, which tests infinitely small disturbances, and still release energy when pushed far enough. We prove a test for ideal motions of any size, in which the plasma carries the magnetic field along and no heat is exchanged. When the field lines close or end on conducting walls, the energy change of the plasma is exactly a sum over its field lines. If no single line, moved on its own, can lower its energy against the gas and magnetic pressure of the undisturbed plasma, then no ideal motion can release energy. This remains true with lines that never close or end, if every finite piece passes the test. For vertical or horizontal fields of one direction in a layer the converse holds as well. For an atmosphere of an ideal gas in such a horizontal field we extend Newcomb's criterion of 1961 from neighbouring heights to every pair of heights; the new criterion is sufficient for field lines of any length, and necessary if they are long enough. Layers that are linearly stable at every wavelength can fail it. In a vertical field, stability at every amplitude can require more than 1.5 times the magnetic energy that linear stability requires. A cylindrical force-free flux rope, uniform along its axis, tied at both ends of a rigid cylinder and with a twist whose magnitude does not increase outward, cannot release magnetic energy by any ideal motion if its field lines make at most half a turn.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/main/lean

Partial Lean 4 coverage for version 3: Lean checks 29 statements carried over from version 2 (Theorems 2, 3, 4, 11, 12, 13 and 16, Corollaries 6 and 17, Propositions 7, 8, 10, 15 and 18, equation (6), and the linear stability of the isothermal atmosphere for γ ≥ 1+b in Section 4.2), checked with lake comparator using nanoda 0.4.32. No step of this paper and no result of the literature is assumed, and only Lean's three standard axioms are used. Not formalized: the theorem at the end of Section 2 for field lines that neither close nor end on walls (Appendix G, new in version 3), the straight-tube calculation in Section 4.2 (new in version 3), Remark 5, the equivalence of linear stability and the second variation of F_C in Section 3, Newcomb's criterion in a general atmosphere, linear instability with the length (14), equations (17) and (21), the example (27), that every field which ideal motion can reach has the same connections (Section 6.2), the rope of Section 6.3 that is continued by a potential field, the tables and the simulations. The guide in the repository has the full list.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000185&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_energy_principle_magnetized_plasmas/

## Contents

- `paper/energy_principle_magnetized_plasmas_v3.pdf`: the paper (v3, 32 pages).
- `paper/energy_principle_magnetized_plasmas_v3.tex`: its LaTeX source.
- `paper/figures/fig_front_atmosphere.pdf, paper/figures/fig_front_vertical.pdf, paper/figures/fig_front_rope.pdf, paper/figures/fig_mechanism.pdf, paper/figures/fig_horizontal.pdf, paper/figures/fig_dynamics.pdf, paper/figures/fig_rope.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE`).
- Earlier public files (`lean/`, prior to `v3`): Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New files added from `v3` on (`lean/README.md`) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 18:41:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981208** (`2026-12-22 18:52:35 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:54:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 01:50:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982094** (`2026-12-29 02:52:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
