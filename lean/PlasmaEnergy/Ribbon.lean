-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.InverseFamily
public import PlasmaEnergy.ParameterIntegral

@[expose] public section

/-!
# The ribbon map of Appendix A

Coordinates `((q, l), y)`: `l` along the field, `q` and `y` across it. The ribbon is `|y| ≤ h(q)`. The sheet
`s = y/h(q)` is constant along field lines. It moves in its own plane by `Ψ (τ κ(s))`, where `κ = 1` in the core and
`κ = 0` for `|s| ≥ 1`. The new distances of the sheets are chosen so that the volume changes exactly by the factor
`1 + τ κ(s) (J(l) - 1)`. The plasma outside moves aside by the difference `δ`, which is cut off by `χ(y)`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace PlasmaEnergy

/-- A family of maps of the plane, smooth in all variables, that starts at the identity; for `0 ≤ c ≤ 1` the maps
are one-to-one and onto with positive determinant. The function `J` is smooth and positive. -/
structure IsSheetFamily (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => Ψ p.1 p.2
  bijective : ∀ c ∈ Icc (0 : ℝ) 1, Function.Bijective (Ψ c)
  det_pos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, 0 < (fderiv ℝ (Ψ c) u).det
  zero : ∀ u, Ψ 0 u = u
  contDiff_jacobian : ContDiff ℝ ∞ J
  jacobian_pos : ∀ l, 0 < J l

/-- The two cutoff functions. -/
structure IsCutoff (κ χ : ℝ → ℝ) (y₀ y₁ : ℝ) : Prop where
  contDiff_core : ContDiff ℝ ∞ κ
  core_mem : ∀ s, κ s ∈ Icc (0 : ℝ) 1
  core_even : ∀ s, κ (-s) = κ s
  core_zero : ∀ s, 1 ≤ |s| → κ s = 0
  contDiff_outer : ContDiff ℝ ∞ χ
  outer_mem : ∀ y, χ y ∈ Icc (0 : ℝ) 1
  outer_even : ∀ y, χ (-y) = χ y
  outer_one : ∀ y, |y| ≤ y₀ → χ y = 1
  outer_zero : ∀ y, y₁ ≤ |y| → χ y = 0
  pos : 0 < y₀
  lt : y₀ < y₁

variable (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J h κ χ : ℝ → ℝ)

/-- The spacing of the sheets that have been moved by `Ψ c`, at the new place `v`. -/
def sheetSpacing (c : ℝ) (v : ℝ × ℝ) : ℝ :=
  let u := Function.invFun (Ψ c) v
  h u.1 * (1 + c * (J u.2 - 1)) / (fderiv ℝ (Ψ c) u).det

/-- The difference between the new and the old position of the sheet `s`, at the place `v`. -/
def sheetShift (τ : ℝ) (v : ℝ × ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, (sheetSpacing Ψ J h (τ * κ t) v - h v.1)

/-- The ribbon map with the parameter `τ`. -/
def ribbon (τ : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  let s := p.2 / h p.1.1
  let v := Ψ (τ * κ s) p.1
  (v, s * h v.1 + χ (s * h v.1) * sheetShift Ψ J h κ τ v s)

/-- The displacement of the plasma just above the ribbon. -/
def outerShift (τ : ℝ) (v : ℝ × ℝ) : ℝ := sheetShift Ψ J h κ τ v 1

end PlasmaEnergy
