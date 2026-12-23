-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Layer
public import PlasmaEnergy.LemmaOne

@[expose] public section

/-!
# Coordinates along and across a straight field

The coordinates `((q, l), y)`: `l` along the field, `q` and `y` across it. For a vertical field (`vert = true`) `l` is the
height; for a horizontal field `q` is the height. The coordinate `y` is measured from `y₀`.
-/

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace PlasmaEnergy

/-- The linear map from the coordinates to space. -/
def axes (vert : Bool) : ((ℝ × ℝ) × ℝ) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => if vert then !₂[p.1.1, p.2, p.1.2] else !₂[p.1.2, p.2, p.1.1]
      map_add' := fun p r => by cases vert <;> ext i <;> fin_cases i <;> rfl
      map_smul' := fun c p => by cases vert <;> ext i <;> fin_cases i <;> rfl }

/-- The coordinates of a point. -/
def coords (vert : Bool) : Space →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => if vert then ((a 0, a 2), a 1) else ((a 2, a 0), a 1)
      map_add' := fun p r => by cases vert <;> rfl
      map_smul' := fun c p => by cases vert <;> rfl }

/-- The point with the coordinates `p`, where `y` is measured from `y₀`. -/
def place (vert : Bool) (y₀ : ℝ) (p : (ℝ × ℝ) × ℝ) : Space := axes vert (p.1, y₀ + p.2)

/-- The height of a point of the plane. -/
def height (vert : Bool) (u : ℝ × ℝ) : ℝ := if vert then u.2 else u.1

/-- The period `L₀` in the plane. -/
def planePeriod (vert : Bool) (L₀ : ℝ) : ℝ × ℝ := if vert then (L₀, 0) else (0, L₀)

/-- The layer: both plates are held if the field is vertical, and nothing is held if it is horizontal. -/
def straightLayer (vert : Bool) (L₀ L₁ H : ℝ) : Region := layer L₀ L₁ H (if vert then plates H else ∅)

/-- A family of maps in the coordinates that is the identity for `|y| ≥ y₁` and respects the layer. -/
structure IsLocalMotion (vert : Bool) (L₀ H y₁ : ℝ) (F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => F p.1 p.2
  bijective : ∀ t, Function.Bijective (F t)
  det_pos : ∀ t p, 0 < (fderiv ℝ (F t) p).det
  start : ∀ p, F 0 p = p
  outside : ∀ t u y, y₁ ≤ |y| → F t (u, y) = (u, y)
  strip : ∀ t p, height vert (F t p).1 ∈ Icc 0 H ↔ height vert p.1 ∈ Icc 0 H
  periodic : ∀ t u y, F t (u + planePeriod vert L₀, y) = F t (u, y) + (planePeriod vert L₀, 0)
  held : vert = true → ∀ t u y, u.2 = 0 ∨ u.2 = H → F t (u, y) = (u, y)

end PlasmaEnergy
