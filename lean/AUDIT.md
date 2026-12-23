# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PlasmaEnergy.convectionLayer_exists_lower` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.convectionLayer_isMinimum` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.convectionLayer_linearlyStable` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.curl_testField` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.drain_functions` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.energy_release_le` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.energy_sub_eq_pointwise` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.energy_sub_eq_sum_lines` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.goldHoyle_isLeastField` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isIncompressibleMinimum_of_convexOn` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isIncompressibleMinimum_of_pointwise` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isIncompressibleMinimum_of_travelTime` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isLeastField_of_isShortest` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isMinimum_of_isShortest` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isMinimum_of_lineStable` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isMinimum_of_pointwise` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isMinimum_of_travelTime` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isothermal_isMinimum_iff` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.isothermal_linearlyStable` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.openAtmosphere_exists_lower` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.openAtmosphere_long_lines` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.rope_isLeastField_of_curl` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.rope_isMinimum` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.straight_field_criterion` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.stratified_exists_lower` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.stratified_isMinimum` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.testBox_isMinimum` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.testBox_not_lineStable` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PlasmaEnergy.thinRope_magneticEnergy_le` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
