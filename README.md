# An Energy Principle for Magnetized Plasmas at Any Amplitude

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/TCHGN.JHTPD](https://mathpreprints.org/TCHGN.JHTPD)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25539583](https://doi.org/10.5281/zenodo.25539583) (all versions: [https://doi.org/10.5281/zenodo.25539582](https://doi.org/10.5281/zenodo.25539582))
**GitHub (v1):** [https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/v1](https://github.com/david44hello/paper_energy_principle_magnetized_plasmas/tree/v1)

## Abstract

The energy principle of 1958 decides whether a magnetized plasma at rest is stable against infinitely small disturbances. It cannot tell whether a plasma that passes this test can still release energy when it is displaced far enough, a question raised by solar flares and by edge eruptions in fusion devices. We derive a criterion for displacements of any size in ideal magnetohydrodynamics. If the field lines close or end on conducting walls, the energy change is exactly a sum over single field lines, each with its own energy in the undisturbed total pressure. If no single line can lower its energy, no ideal motion of any size can release energy. For a layer whose field has one direction, vertical or horizontal, the criterion is exact, necessary as well as sufficient. For an atmosphere in such a horizontal field, with lines of any length, it extends Newcomb's criterion of 1961 from neighbouring heights to every pair of heights, and it shows that atmospheres which are linearly stable at every wavelength can still be displaced to states of lower energy. In a vertical field, stability at every amplitude can take more than 1.5 times the magnetic energy that linear stability takes. In axisymmetric simulations of a layer between the two limits weak kicks come back, while stronger ones release energy. For sheared fields anchored at both ends, as in the solar corona, we prove that a force-free field has the least magnetic energy for its boundary flux and footpoint connections if every field line is a shortest path between its ends, with length weighted by the field strength. It follows that a cylindrical force-free flux rope, uniform along its axis and tied at both ends of a rigid cylinder, with a twist whose magnitude does not increase outward, cannot release magnetic energy by any ideal motion, however large, if its field lines make at most half a turn.

## Contents

- `paper/energy_principle_magnetized_plasmas_v1.pdf`: compiled PDF (`26` pages, v1).
- `paper/energy_principle_magnetized_plasmas.tex`: standalone LaTeX source (self-contained bibliography).
- `paper/figures/`: vector PDF figures (`fig_horizontal.pdf`, `fig_dynamics.pdf`, `fig_rope.pdf`).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode energy_principle_magnetized_plasmas.tex
pdflatex -interaction=nonstopmode energy_principle_magnetized_plasmas.tex
pdflatex -interaction=nonstopmode energy_principle_magnetized_plasmas.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 18:41:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981208** (`2026-12-22 18:52:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
