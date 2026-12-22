-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.RibbonSmooth

public section

/-!
# The derivative of the ribbon map along the field
-/

open scoped ContDiff
open Set

namespace PlasmaEnergy

variable {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ : ℝ}

/-- Every parameter in the unit interval is a value of the smooth transition. -/
private theorem exists_transition_parameter {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ r : ℝ, Real.smoothTransition r = τ := by
  have hmem :
      τ ∈ Icc (Real.smoothTransition (0 : ℝ)) (Real.smoothTransition 1) := by
    simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using hτ
  rcases
      (intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        Real.smoothTransition.continuous.continuousOn) hmem with
    ⟨r, _, hr⟩
  exact ⟨r, hr⟩

/-- Restricting to an affine line determines the derivative in its direction.
The second component is differentiated by the chain rule. -/
private theorem fderiv_field_of_curve
    {F : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ)}
    {P : ℝ × ℝ → ℝ × ℝ} {N : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ} {y : ℝ}
    (hF : DifferentiableAt ℝ F (u, y))
    (hP : DifferentiableAt ℝ P u)
    (hN : DifferentiableAt ℝ N (P u))
    (hcurve : ∀ t : ℝ,
      F (u + t • ((0, 1) : ℝ × ℝ), y) =
        (P (u + t • ((0, 1) : ℝ × ℝ)),
          N (P (u + t • ((0, 1) : ℝ × ℝ))))) :
    fderiv ℝ F (u, y) ((0, 1), 0) =
      (fderiv ℝ P u (0, 1),
        fderiv ℝ N (P u) (fderiv ℝ P u (0, 1))) := by
  have hline :
      HasDerivAt
        (fun t : ℝ => u + t • ((0, 1) : ℝ × ℝ))
        ((0, 1) : ℝ × ℝ) 0 := by
    simpa using
      (((hasDerivAt_id (0 : ℝ)).smul_const
        ((0, 1) : ℝ × ℝ)).const_add u)

  have hline3 :
      HasDerivAt
        (fun t : ℝ => (u + t • ((0, 1) : ℝ × ℝ), y))
        (((0, 1), 0) : (ℝ × ℝ) × ℝ) 0 :=
    hline.prodMk (hasDerivAt_const (0 : ℝ) y)

  have hleft :
      HasDerivAt
        (fun t : ℝ => F (u + t • ((0, 1) : ℝ × ℝ), y))
        (fderiv ℝ F (u, y) ((0, 1), 0)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline3 (by simp)

  have hplane :
      HasDerivAt
        (fun t : ℝ => P (u + t • ((0, 1) : ℝ × ℝ)))
        (fderiv ℝ P u (0, 1)) 0 :=
    hP.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)

  have hnormal :
      HasDerivAt
        (fun t : ℝ => N (P (u + t • ((0, 1) : ℝ × ℝ))))
        (fderiv ℝ N (P u) (fderiv ℝ P u (0, 1))) 0 :=
    hN.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hplane (by simp)

  have heq :
      (fun t : ℝ => F (u + t • ((0, 1) : ℝ × ℝ), y)) =
        (fun t : ℝ =>
          (P (u + t • ((0, 1) : ℝ × ℝ)),
            N (P (u + t • ((0, 1) : ℝ × ℝ))))) :=
    funext hcurve
  rw [heq] at hleft
  exact hleft.unique (hplane.prodMk hnormal)

/-- The derivative along the field in the ribbon. It contains no derivative of `κ`. -/
theorem ribbon_deriv_core (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) (hhy : ∀ q, h q < y₀) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ} {y : ℝ}
    (hy : |y| ≤ h u.1) :
    let s := y / h u.1
    let e := fderiv ℝ (Ψ (τ * κ s)) u (0, 1)
    fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y) ((0, 1), 0)
      = (e, fderiv ℝ (fun v : ℝ × ℝ => s * h v.1 + sheetShift Ψ J h κ τ v s) (Ψ (τ * κ s) u) e) := by
  let s : ℝ := y / h u.1
  let N : ℝ × ℝ → ℝ :=
    fun v => s * h v.1 + sheetShift Ψ J h κ τ v s
  change
    fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y) ((0, 1), 0) =
      (fderiv ℝ (Ψ (τ * κ s)) u (0, 1),
        fderiv ℝ N (Ψ (τ * κ s) u)
          (fderiv ℝ (Ψ (τ * κ s)) u (0, 1)))

  have hs : |s| ≤ 1 := by
    change |y / h u.1| ≤ (1 : ℝ)
    rw [abs_div, abs_of_pos (hh0 u.1)]
    exact (div_le_iff₀ (hh0 u.1)).2 (by simpa only [one_mul] using hy)

  have hχ : ∀ v : ℝ × ℝ, χ (s * h v.1) = 1 := by
    intro v
    apply hκ.outer_one
    calc
      |s * h v.1| = |s| * h v.1 := by
        rw [abs_mul, abs_of_pos (hh0 v.1)]
      _ ≤ 1 * h v.1 :=
        mul_le_mul_of_nonneg_right hs (hh0 v.1).le
      _ ≤ y₀ := by
        simpa only [one_mul] using (hhy v.1).le

  obtain ⟨r, hr⟩ := exists_transition_parameter hτ

  have hR : ContDiff ℝ ∞ (ribbon Ψ J h κ χ τ) := by
    have hi :
        ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (r, p)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def, hr] using
      (contDiff_ribbon hΨ hκ hh hh0).comp hi

  have hS :
      ContDiff ℝ ∞ (fun v : ℝ × ℝ => sheetShift Ψ J h κ τ v s) := by
    have hi :
        ContDiff ℝ ∞ (fun v : ℝ × ℝ => ((r, v), s)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    simpa only [Function.comp_def, hr] using
      (contDiff_sheetShift hΨ hκ hh).comp hi

  have hN : ContDiff ℝ ∞ N := by
    exact (contDiff_const.mul (hh.comp contDiff_fst)).add hS

  have hP : ContDiff ℝ ∞ (Ψ (τ * κ s)) := by
    have hi :
        ContDiff ℝ ∞ (fun v : ℝ × ℝ => (τ * κ s, v)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def] using hΨ.contDiff.comp hi

  refine fderiv_field_of_curve
    (hR.differentiable (by simp) (u, y))
    (hP.differentiable (by simp) u)
    (hN.differentiable (by simp) (Ψ (τ * κ s) u)) ?_
  intro t
  have hfst :
      (u + t • ((0, 1) : ℝ × ℝ)).1 = u.1 := by
    simp
  have hsheet :
      y / h (u + t • ((0, 1) : ℝ × ℝ)).1 = s := by
    rw [hfst]
  simp only [ribbon, hsheet, N, hχ, one_mul]

end PlasmaEnergy
