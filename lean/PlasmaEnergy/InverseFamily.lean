-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# The inverse of a smooth bijection with invertible derivative is smooth
-/

open scoped ContDiff

namespace PlasmaEnergy

theorem contDiff_of_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {F G : E → E} (hF : ContDiff ℝ ∞ F) (hFG : ∀ y, F (G y) = y) (hGF : ∀ x, G (F x) = x)
    (hd : ∀ x, (fderiv ℝ F x).det ≠ 0) : ContDiff ℝ ∞ G := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, F x = y := ⟨G y, hFG y⟩
  let e : E ≃L[ℝ] E := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero (hd x)
  have he : HasFDerivAt F (e : E →L[ℝ] E) x := by
    have h1 : (e : E →L[ℝ] E) = fderiv ℝ F x := (fderiv ℝ F x).coe_toContinuousLinearEquivOfDetNeZero (hd x)
    rw [h1]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have h2 := hF.contDiffAt.to_localInverse he (by simp)
  refine h2.congr_of_eventuallyEq ?_
  have h3 := (hF.contDiffAt.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
  filter_upwards [h3] with z hz
  rw [← hGF ((hF.contDiffAt.localInverse he (by simp)) z)]
  exact congrArg G hz.symm

end PlasmaEnergy
