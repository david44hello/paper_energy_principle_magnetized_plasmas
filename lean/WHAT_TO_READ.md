# What to read

This guide explains what the Lean files prove about *An Energy Principle for Magnetized Plasmas at Any Amplitude* and where to look. Section, theorem and equation numbers are those of version 1 of the paper ([doi:10.5281/zenodo.25539583](https://doi.org/10.5281/zenodo.25539583)).

## The short version

1. The main results are Theorems 2, 3, 4, 11, 12, 13 and 16, Corollaries 6 and 17, and Propositions 7, 8, 10, 15 and 18. Two more statements that the abstract uses are included: equation (6), the energy change as a sum over the field lines, and the linear stability of the isothermal atmosphere (Section 4.2). Together they are 29 theorems in Lean.
2. Nothing is assumed: no published result and no step of the paper is a hypothesis.
3. To trust the result you need to read `RegistryChallenge.lean`. It has all definitions and the 29 statements in one file, and it imports Mathlib only. Lean checks the rest.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `PlasmaEnergy/Defs.lean` and states the theorems with open proofs. The library proves the same statements under the same names, and `RegistrySolution.lean` collects them. All names begin with `PlasmaEnergy.`

| Paper | Lean | File |
| --- | --- | --- |
| Equation (6) | `energy_sub_eq_sum_lines` | `LineSum` |
| Theorem 2 (criterion) | `isMinimum_of_lineStable` | `TheoremTwo` |
| Theorem 2 (bound for the release) | `energy_release_le` | `TheoremTwo` |
| Theorem 3 | `straight_field_criterion` | `TheoremThree` |
| Theorem 4 (a) | `stratified_isMinimum` | `Stratified` |
| Theorem 4 (b) | `stratified_exists_lower` | `LongLines` |
| Corollary 6 | `isothermal_isMinimum_iff` | `Isothermal` |
| Section 4.2 (linear stability) | `isothermal_linearlyStable` | `IsothermalLinear` |
| Proposition 7 (functions) | `drain_functions` | `DrainFunctions` |
| Proposition 7 (lower states) | `openAtmosphere_exists_lower` | `Drain` |
| Proposition 7 (last sentence) | `openAtmosphere_long_lines` | `Drain` |
| Proposition 8 (linear stability) | `convectionLayer_linearlyStable` | `ConvectionLinear` |
| Proposition 8 (lower states) | `convectionLayer_exists_lower` | `ConvectionLower` |
| Proposition 10 | `convectionLayer_isMinimum` | `UpperBound` |
| Theorem 11 (identity) | `energy_sub_eq_pointwise` | `Pointwise` |
| Theorem 11 (test on pairs of points) | `isMinimum_of_pointwise` | `Pointwise` |
| Theorem 11 (incompressible fluid) | `isIncompressibleMinimum_of_pointwise` | `Pointwise` |
| Theorem 11 (convex total pressure) | `isIncompressibleMinimum_of_convexOn` | `Pointwise` |
| Theorem 12 (least field) | `isLeastField_of_isShortest` | `ShortestPaths` |
| Theorem 12 (ideal motion) | `isMinimum_of_isShortest` | `ShortestPaths` |
| Theorem 13 (a) (least field) | `rope_isLeastField_of_curl` | `RopeMagnetic` |
| Theorem 13 (a) (ideal motion) | `rope_isMinimum` | `Rope` |
| Theorem 13 (b) | `goldHoyle_isLeastField` | `RopeMagnetic` |
| Proposition 15 | `thinRope_magneticEnergy_le` | `ThinRope` |
| Theorem 16 | `isIncompressibleMinimum_of_travelTime` | `TravelTime` |
| Corollary 17 | `isMinimum_of_travelTime` | `TravelTime` |
| Proposition 18 (field) | `curl_testField` | `TestBox` |
| Proposition 18 (line) | `testBox_not_lineStable` | `TestBox` |
| Proposition 18 (minimum) | `testBox_isMinimum` | `TestBox` |

## The definitions

All are in `PlasmaEnergy/Defs.lean`. Units with $\mu_0 = 1$.

1. **The region.** `Region` is a closed set of $\mathbb{R}^3$ with a group of periods, one cell, and the walls that hold the ends of the field lines (`held`). If nothing is periodic, the group is trivial and the cell is the region. `IsRegular` has the conditions on these data. That the cell is bounded is a separate hypothesis of the theorems that need it.
2. **Smooth up to the walls** (`SmoothUpTo`) means smooth on an open neighbourhood of the closed region.
3. **The maps.** `IsPlasmaMap` is a one-to-one map of the closed region onto itself, smooth up to the walls, with $J > 0$, that commutes with the periods and does not move the held walls. `IsMotion` is a smooth family of such maps that starts at the identity, and `IsAdmissible` says that a map can be reached by a motion. These are the admissible maps of Section 2.
4. **The equilibrium.** `IsBalanced` is equation (1) with smooth functions, positive density, a divergence-free field, and a field tangent to the walls that are not held. `IsEquilibrium` adds the gas: an internal energy that is twice continuously differentiable and convex in the volume, and a positive pressure that fits density and entropy. The field may have zeros, which the paper excludes in Section 2 but allows for Theorem 11.
5. **The energy.** `energy X` is $W[\mathbf{X}]$, equation (3). `IsMinimum` says $W[\mathbf{X}] \ge W[\mathrm{id}]$ for all admissible maps. `IsIncompressibleMinimum` says this for the admissible maps with $J = 1$ and the energy without the gas. The maps between the identity and $\mathbf{X}$ need not have $J = 1$, so the class contains all motions of the fluid.
6. **Single lines.** `IsLine c T` is a field line, with the parameter $t$, $\mathrm{d}t = \mathrm{d}l/|\mathbf{B}_0|$, that runs between held walls or closes. `IsCompetitor` are the admitted curves and functions $J$ (the curve is piecewise smooth and can be deformed into the line inside the region, with fixed held ends or a fixed period, and $J$ is positive, piecewise smooth, bounded, and bounded away from zero), `lineEnergy` is $F_C$, equation (5), and `LineStable` says that $F_C$ is never negative.
7. **Linear stability** (`LinearlyStable`): the energy of $\mathbf{a} + \varepsilon\,\boldsymbol\xi(\mathbf{a})$ is twice continuously differentiable near $\varepsilon = 0$, and its second derivative at $0$ is not negative, for every smooth periodic displacement that vanishes on the walls. This definition is for regions with a bounded cell, all of whose walls are held. `isothermal_linearlyStable` states the same for the isothermal atmosphere, where nothing is held and the displacements are horizontal at the plates.
8. **The atmosphere without an upper plate** (`openAtmosphere`). Its cell is not bounded. The equilibrium falls off exponentially with the height, and the motions of Proposition 7 are the identity above some height (`IsIdentityAbove`), so both energies in this statement are finite integrals.
9. **Fields with the same connections** (`HasSameConnections`): smooth, divergence-free fields with the same normal component at every point where the wall is a differentiable surface. For almost every point of the region: if a line of $\mathbf{B}_0$ runs through it from footpoint to footpoint, then a line of $\mathbf{B}$ connects the same two footpoints, along a path that can be deformed into it. The paper says "for almost every point of the wall where the flux enters". Since $\mathrm{d}\mathbf{a} = \mathrm{d}\Psi\,\mathrm{d}t$ along a bundle of lines, this is the same condition.
10. **The rope** (`IsRope`) has the twist $Q$ and the axial component $b > 0$ as functions of the radius. `goldHoyle` is equation (40).

That these conditions can be fulfilled is shown for five examples of the paper: `isothermal_isEquilibrium` and `openAtmosphere_isEquilibrium` in `PlasmaEnergy/Equilibria.lean` for the atmospheres of Corollary 6 and Proposition 7, `convectionLayer_isEquilibrium` in `PlasmaEnergy/Example.lean` for the layer of Propositions 8 and 10, `exists_goldHoyle` in `PlasmaEnergy/RopeMagnetic.lean` for the rope of Theorem 13 (b) and Proposition 15, and `exists_isTestBox` in `PlasmaEnergy/TestBox.lean` for the box of Proposition 18.

## What the statements cover, and what they do not

1. **Periods.** Where the paper says "for every length" or "at every wavelength", the statements hold for all horizontal periods.
2. **Equation (6) and Theorem 2.** The integral over the flux is written as an integral over the volume. For almost every point one takes $F_C/T$, or $\sup(-F_C)/T$, for the line through it.
3. **Theorem 12.** The first part needs a region without periods whose wall is a continuously differentiable surface up to countably many curves (`HasPiecewiseSmoothWall`), for example a cylinder or a box. The second part does not need this. That the field is force-free is not a separate hypothesis of the first part.
4. **Theorem 13.** The first part of (a) asks that the forces balance and that the field is force-free, but not that the pressure is uniform. Part (b) has conditions on the region and the field only. As the paper says, half a turn is a limit for this theorem and not a threshold of instability. The value $Q(0)$ does not enter the field. If $|Q|$ does not increase, it is at least the limit of $|Q(r)|$ for $r \to 0$, so the statement contains that of the paper.
5. **Theorem 16.** The number $\lambda$ of the paper is called `μ`. The condition $T\sqrt{\lambda} \le \pi$ always holds for $\lambda = 0$.
6. **Lemmas.** Lemmas 1, 9 and 14 are steps of the proofs and are not compared. Lemma 1 is `Plasma.IsEquilibrium.energy_sub_energy_id` in `PlasmaEnergy/LemmaOne.lean`, and Lemma 14 is `helix_le_length` with `helix_length_eq` in `PlasmaEnergy/Sphere.lean`. Lemma 9 is not stated in general: `PlasmaEnergy/Calibration.lean` and `PlasmaEnergy/UpperBound.lean` carry out its argument for the function $S$ of Proposition 10. That the field of Proposition 18 is tangent to the walls $z = 0$ and $z = \pi$ is `testField_tangent` in `PlasmaEnergy/TestBox.lean`.
7. **Not formalized.** Remark 5 on parallel tubes, the equivalence of linear stability and the second variation of $F_C$ in Section 3, Newcomb's criterion for neighbouring heights in a general atmosphere (Section 4.1), linear instability for $\gamma < 1 + b$ and the critical length of linear theory (14), the formula for a fixed temperature (17), the threshold (21), the example (36), that every field which ideal motion can reach has the same connections (Section 6.2), the rope of Section 6.3 that is continued by a potential field, the tables, the simulations of Section 5, and the physical discussion.
8. **No dynamics.** As in the paper, the theorems are about the energies of states that ideal motion can reach. They do not say that a given disturbance reaches them.

## How the proofs are organized

All files are in `PlasmaEnergy/`.

| Result | Main files |
| --- | --- |
| Lemma 1, flow of the field, field lines | `Volume`, `LemmaOne`, `FieldFlow`, `FieldDerivative`, `FieldLines` |
| Equation (6), Theorem 2 | `LineSum`, `TheoremTwo` |
| Theorem 3 | `Smoothing`, `Tent`, `VerticalCurve`, `HorizontalCurve` (the test curve), `Ribbon`, `RibbonSmooth`, `RibbonDerivative`, `RibbonGeometry`, `RibbonBijective`, `PlaneFamily` (the map), `Thickness`, `RibbonBounds`, `RibbonInner`, `RibbonOuter`, `OuterEnergy`, `RibbonIntegral`, `RibbonEnergy` (its energy), `TheoremThree` |
| Theorem 4, Corollary 6 | `Enthalpy`, `Stratified`, `LongLines`, `IsothermalCalculus`, `Isothermal` |
| Section 4.2, linear stability | `IsothermalLinear` |
| Proposition 7 | `DrainFunctions`, `DrainCurve`, `CutMotion`, `Drain` |
| Propositions 8 and 10 | `Layer`, `LinearForm`, `ConvectionLinear`, `ConvectionLower`, `Certificate`, `Calibration`, `UpperBound` |
| Theorem 11 | `Pointwise` |
| Theorem 12 | `WallCharts`, `Tube`, `ShortestPaths` |
| Theorem 13 | `Sphere` (Lemma 14), `RopeLines`, `Rope`, `RopeMagnetic` |
| Proposition 15 | `Curl`, `FrozenPotential`, `ChordPotential`, `RopePotential`, `RopeTwist`, `RopeTransport`, `ThinRope` |
| Theorem 16, Corollary 17 | `TravelTime` |
| Proposition 18 | `Curl`, `FrozenPotential`, `CurlInequality`, `TestBox` |

`ParameterIntegral` (smooth dependence of an integral on parameters) is adapted from a file of [a public library](https://github.com/openai/math), under the Apache License 2.0. All other files are written for this paper.

## Where the Lean proof differs from the paper

1. **The maps of the plane (Appendix A, step 2).** The paper extends the moving curve to a family of maps by the isotopy extension theorem. In Lean the family is given by explicit formulas.
2. **The functions of Proposition 7 (Appendix B).** The paper differentiates $F$. In Lean the integrals are written over a fixed half line with a parameter in $(0, 1)$, and only the second one is differentiated. The mean value theorem then shows that $F$ increases strictly for $c \le 2\kappa b$. For $c \ge 2\kappa b$ it is positive.
3. **The curve of Proposition 7 (Appendix B).** Each leg is divided into many pieces of equal height, and in each piece $J$ is constant. Convexity bounds its energy by that of the smooth leg, up to an error that tends to zero with the height of the pieces.
4. **The identity near the upper plate (Appendix B).** The paper reads this off from the construction of Appendix A. In Lean a motion between two plates is changed so that the time runs more slowly near the upper plate and stands still in a neighbourhood of it.
5. **Tubes of field lines (Theorem 12).** The change of variables $\mathrm{d}\mathbf{x} = \mathrm{d}\Psi\,\mathrm{d}t$ is proved with charts of the smooth part of the wall and the flow of the field.
6. **Helicity (Propositions 15 and 18).** One lemma serves both results: the change of the field under a motion has a vector potential that vanishes on the held walls and has no tangential part on the free walls (`exists_frozen_potential`). So the extension of two functions into the box (Appendix C) and the relative helicity (Appendix D) are not needed.
7. **The potential of the change of the field (Proposition 15, Appendix D).** The paper uses the Biot–Savart integral and the bound $\pi R$. In Lean the potential is an integral along the chords of the cylinder, with the bound $2R$, which is smaller than $\pi R$, so condition (44) is more than enough.
8. **Theorem 11.** The paper integrates by parts. In Lean the integral of a derivative along the field vanishes because the flow of the field preserves the volume (`FieldDerivative`).
9. **Theorem 12, second part.** The paper derives it from the first part. In Lean it follows from Theorem 2 and the energy of each single line, so no condition on the wall is needed.
10. **Proposition 8, linear stability.** In Lean the second derivative of the full energy is bounded from below. The last step is the inequality of the paper for one line, with a function $v$ that is larger by $1/5000$ and with other intervals for the polynomial.
11. **Proposition 10.** In Lean the inequality of Lemma 9 is applied to the map of the plasma in three dimensions, without Theorem 3.

None of these changes a statement of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
