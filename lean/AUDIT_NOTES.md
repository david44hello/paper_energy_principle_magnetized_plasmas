# Notes on scope

## Hypotheses

No theorem takes a published result or a step of the paper as a hypothesis. The hypotheses of the 29 compared theorems are the conditions of the paper:

- the region is regular (`Region.IsRegular`), and its cell is bounded where a theorem says so,
- the forces balance (`Plasma.IsBalanced`) or the plasma is in equilibrium (`Plasma.IsEquilibrium`),
- the gas is ideal with $\gamma > 1$ (`Gas.IsIdeal`) where the paper asks for this,
- the conditions on field lines, total pressure, twist or field strength of the theorem,
- a piecewise smooth wall (`HasPiecewiseSmoothWall`) in the first part of Theorem 12. The paper does not name this condition.

For the layers and atmospheres the entropy is any function for which they are in equilibrium.

## Reading the main theorems

- `IsMinimum` compares the energies of all admissible maps, so of all maps that can be reached from the identity by a smooth family of maps with the same wall conditions.
- `IsIncompressibleMinimum` compares the admissible maps with $J = 1$. The maps between the identity and such a map need not have $J = 1$. This class contains all motions of the incompressible fluid.
- `energy_release_le` uses the upper integral, as the paper does, because the supremum over all curves need not be a measurable function of the line.
- In `straight_field_criterion` the motion to a lower state stays below any given energy barrier. The statement is about the energies of states and not about the kinetic energy of a motion.
- `isothermal_isMinimum_iff` and `stratified_exists_lower` ask for equilibrium at all periods. The equilibrium of a layer does not depend on the periods.
- `openAtmosphere_exists_lower` and `openAtmosphere_long_lines` are about an atmosphere without an upper plate, whose cell is not bounded. The equilibrium falls off exponentially with the height and the motions do not move the points above some height, so both energies are finite.
- `IsLeastField` depends on the region and the field only, not on the gas.
- `thinRope_magneticEnergy_le` is about the magnetic energy $\int |\mathbf{v}|^2/(2J)\,\mathrm{d}\mathbf{a}$ (`Plasma.magneticEnergy`). `Plasma.IsBalanced.magneticEnergy_eq` in `PlasmaEnergy/Curl.lean` shows that this is the integral of $|\mathbf{B}|^2/2$ for the field $\mathbf{B}$ after the motion. It is not one of the compared theorems.

## Conventions

- Lean gives an integral the value zero if the function is not integrable, and a derivative the value zero where a function is not differentiable. The functions in the statements are smooth up to the walls and the cells bounded, so this does not matter, with three exceptions. The integrals of equation (16) converge, as `drain_functions` states. The energies of the atmosphere without an upper plate are finite, because the motions are the identity above some height. An admitted curve may have finitely many corners, and the value of the derivative there does not change the integral.
- The function $w$ of equation (4) and the energy density contain $J/\rho_0$ and $1/J$. They are used only for $J > 0$ and $\rho_0 > 0$.
- `maxHeartbeats` is raised in `PlasmaEnergy/RibbonEnergy.lean` and `PlasmaEnergy/CutMotion.lean`, for one long declaration each. This option limits only the time of the search for a proof and has no influence on the check by the kernel.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
