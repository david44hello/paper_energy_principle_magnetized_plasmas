-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.RibbonEnergy
public import PlasmaEnergy.StraightLines
public import PlasmaEnergy.VerticalCurve
public import PlasmaEnergy.HorizontalCurve
public import PlasmaEnergy.TheoremTwo

public section

/-!
# Theorem 3: for straight fields the test on single lines is exact
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma}

/-- **Theorem 3.** Let a plasma be in equilibrium between two plates, with a vertical field, directed upwards, that the plates hold
or with a horizontal field in the direction of the first axis, for positive height and periods, and let total pressure, density and
potential depend on the height only. The equilibrium is an absolute minimum if and only if no admitted curve lowers the
energy of a single line. If one does, states of lower energy can be reached through admissible states whose energy exceeds
that of the equilibrium by as little as we like. -/
theorem straight_field_criterion {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (hP : P.IsEquilibrium)
    (hF : P.IsVertical L₀ L₁ H ∨ P.IsHorizontal L₀ L₁ H) :
    (P.IsMinimum ↔ P.LineStable) ∧
      (¬P.LineStable → ∀ ε > 0, ∃ Y, P.region.IsMotion Y ∧ P.energy (Y 1) < P.energy id ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P.energy (Y t) ≤ P.energy id + ε) := by
  obtain ⟨vert, hS, hfam⟩ : ∃ vert, P.IsStraight vert L₀ L₁ H ∧ (¬P.LineStable →
      ∃ (q₀ y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ), (vert = false → q₀ ∈ Icc 0 H) ∧
        IsPlaneFamily vert L₀ H Ψ J ∧ planeEnergy P vert L₀ H y₀ Ψ J q₀ < 0) := by
    rcases hF with hF | hF
    · refine ⟨true, hF, fun h => ?_⟩
      obtain ⟨q₀, y₀, Ψ, J, h2, h3⟩ := exists_plane_family_vertical h₀ h₁ hH hP hF h
      exact ⟨q₀, y₀, Ψ, J, by simp, h2, h3⟩
    · refine ⟨false, hF, fun h => ?_⟩
      obtain ⟨q₀, y₀, Ψ, J, h1, h2, h3⟩ := exists_plane_family_horizontal h₀ h₁ hH hP hF h
      exact ⟨q₀, y₀, Ψ, J, fun _ => h1, h2, h3⟩
  have key : ¬P.LineStable → ∀ ε > 0, ∃ Y, P.region.IsMotion Y ∧ P.energy (Y 1) < P.energy id ∧
      ∀ t ∈ Icc (0 : ℝ) 1, P.energy (Y t) ≤ P.energy id + ε := by
    intro h
    obtain ⟨q₀, y₀, Ψ, J, h1, h2, h3⟩ := hfam h
    exact exists_lower_motion h₀ h₁ hH hP hS h1 h2 h3
  have hb : Bornology.IsBounded P.region.cell := by
    rw [hS.region_eq]; exact isBounded_layer_cell
  refine ⟨⟨fun hmin => ?_, isMinimum_of_lineStable hP hb (linesClose_of_straight h₀ hH hP.toIsBalanced hS)⟩, key⟩
  by_contra h
  obtain ⟨Y, hY, hlow, -⟩ := key h 1 one_pos
  exact (hmin (Y 1) ⟨hY.isPlasmaMap 1 (by simp), Y, hY, fun _ _ => rfl⟩).not_gt hlow

end PlasmaEnergy
