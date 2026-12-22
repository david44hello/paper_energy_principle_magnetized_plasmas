-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.StraightEnergy
public import PlasmaEnergy.PlaneFamily

@[expose] public section

/-!
# The energy of the lines under a family of plane maps
-/

open MeasureTheory Set

noncomputable section

namespace PlasmaEnergy

/-- The function `w` along the plane map `Ψ c` with the change of volume `1 + c (J - 1)`, in the plane `y = y₀`. -/
def planeW (P : Plasma) (vert : Bool) (y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ) (c : ℝ) (u : ℝ × ℝ) : ℝ :=
  P.w (place vert y₀ (u, 0)) (place vert y₀ (Ψ c u, 0))
    (axes vert (P.strength vert (place vert y₀ (u, 0)) • (fderiv ℝ (Ψ c) u (0, 1), 0))) (1 + c * (J u.2 - 1))

/-- The energy of the line `q = q₀` under the plane map `Ψ 1`, up to the constant strength of the field. -/
def planeEnergy (P : Plasma) (vert : Bool) (L₀ H y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ) (q₀ : ℝ) : ℝ :=
  ∫ l in alongRange vert L₀ H, planeW P vert y₀ Ψ J 1 (q₀, l)

end PlasmaEnergy
