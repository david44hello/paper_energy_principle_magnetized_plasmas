-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Ribbon

public section

/-!
# The ribbon map is smooth
-/

open scoped ContDiff
open Set

namespace PlasmaEnergy

variable {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ : ℝ}

/-- The determinant of a linear map of the plane. -/
theorem det_plane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem IsSheetFamily.apply_invFun (hΨ : IsSheetFamily Ψ J) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    Ψ c (Function.invFun (Ψ c) v) = v :=
  Function.rightInverse_invFun (hΨ.bijective c hc).2 v

theorem IsSheetFamily.invFun_apply (hΨ : IsSheetFamily Ψ J) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (u : ℝ × ℝ) :
    Function.invFun (Ψ c) (Ψ c u) = u :=
  Function.leftInverse_invFun (hΨ.bijective c hc).1 u

/-- The inverse maps depend smoothly on the parameter and on the point. The parameter runs through `[0, 1]`. -/
theorem contDiff_invFun (hΨ : IsSheetFamily Ψ J) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {c : E → ℝ} (hc : ContDiff ℝ ∞ c) (hc1 : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) => Function.invFun (Ψ (c p.1)) p.2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hF : ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) => (p.1, Ψ (c p.1) p.2) :=
    contDiff_fst.prodMk (hΨ.contDiff.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))
  have key := contDiff_of_inverse (G := fun p : E × (ℝ × ℝ) => (p.1, Function.invFun (Ψ (c p.1)) p.2)) hF
    (fun p => by simp only [hΨ.apply_invFun (hc1 _)]) (fun p => by simp only [hΨ.invFun_apply (hc1 _)]) ?_
  · exact contDiff_snd.comp key
  intro p hdet
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet)
  refine hx0 ?_
  have hx1 : fderiv ℝ (fun p : E × (ℝ × ℝ) => (p.1, Ψ (c p.1) p.2)) p x = 0 := hx
  have hΦ : ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) => Ψ (c p.1) p.2 := contDiff_snd.comp hF
  have h1 : fderiv ℝ (fun p : E × (ℝ × ℝ) => (p.1, Ψ (c p.1) p.2)) p
      = (ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).prod (fderiv ℝ (fun p : E × (ℝ × ℝ) => Ψ (c p.1) p.2) p) :=
    (hasFDerivAt_fst.prodMk (hΦ.differentiable (by simp) p).hasFDerivAt).fderiv
  rw [h1, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hx1
  have h2 : x.1 = 0 := hx1.1
  have h3 : HasFDerivAt (Ψ (c p.1)) ((fderiv ℝ (fun p : E × (ℝ × ℝ) => Ψ (c p.1) p.2) p).comp
      (ContinuousLinearMap.inr ℝ E (ℝ × ℝ))) p.2 := by
    have h4 : HasFDerivAt (fun u : ℝ × ℝ => (p.1, u)) (ContinuousLinearMap.inr ℝ E (ℝ × ℝ)) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    exact HasFDerivAt.comp (g := fun p : E × (ℝ × ℝ) => Ψ (c p.1) p.2) p.2
      (hΦ.differentiable (by simp) p).hasFDerivAt h4
  have h5 : fderiv ℝ (Ψ (c p.1)) p.2 x.2 = 0 := by
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← h2]
    exact hx1.2
  have h6 : x.2 = 0 := by
    by_contra h7
    refine (hΨ.det_pos _ (hc1 p.1) p.2).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 ?_)
    exact (Submodule.ne_bot_iff _).2 ⟨x.2, h5, h7⟩
  exact Prod.ext h2 h6

/-- The determinant of the derivative of the maps is smooth in the parameter and the point. -/
theorem contDiff_det (hΨ : IsSheetFamily Ψ J) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    {g : E → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : E => (fderiv ℝ (Ψ (c p)) (g p)).det := by
  have h1 : ContDiff ℝ ∞ fun p : E => fderiv ℝ (Ψ (c p)) (g p) :=
    ContDiff.fderiv (f := fun p u => Ψ (c p) u)
      (hΨ.contDiff.comp ((hc.comp contDiff_fst).prodMk contDiff_snd)) hg (by simp)
  simp only [det_plane]
  have h2 : ∀ e : ℝ × ℝ, ContDiff ℝ ∞ fun p : E => fderiv ℝ (Ψ (c p)) (g p) e := fun e =>
    h1.clm_apply contDiff_const
  exact ((h2 _).fst.mul (h2 _).snd).sub ((h2 _).fst.mul (h2 _).snd)

/-- The spacing is smooth in all variables. The parameter runs through `[0, 1]`. -/
theorem contDiff_sheetSpacing (hΨ : IsSheetFamily Ψ J) (hh : ContDiff ℝ ∞ h) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {c : E → ℝ} (hc : ContDiff ℝ ∞ c) (hc1 : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) => sheetSpacing Ψ J h (c p.1) p.2 := by
  have h1 := contDiff_invFun hΨ hc hc1
  have h2 : ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) => c p.1 := hc.comp contDiff_fst
  have h3 := contDiff_det hΨ h2 h1
  exact ((hh.comp h1.fst).mul (contDiff_const.add (h2.mul ((hΨ.contDiff_jacobian.comp h1.snd).sub
    contDiff_const)))).div h3 fun p => (hΨ.det_pos _ (hc1 p.1) _).ne'

/-- The spacing is positive. -/
theorem sheetSpacing_pos (hΨ : IsSheetFamily Ψ J) (hh0 : ∀ q, 0 < h q) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (v : ℝ × ℝ) : 0 < sheetSpacing Ψ J h c v := by
  have h1 : 0 < 1 + c * (J (Function.invFun (Ψ c) v).2 - 1) := by
    have h2 := hΨ.jacobian_pos (Function.invFun (Ψ c) v).2
    rcases hc.1.eq_or_lt with h3 | h3
    · simp [← h3]
    · nlinarith [mul_pos h3 h2, hc.2]
  exact div_pos (mul_pos (hh0 _) h1) (hΨ.det_pos c hc _)

private theorem transition_mul_mem (hκ : IsCutoff κ χ y₀ y₁) (r s : ℝ) :
    Real.smoothTransition r * κ s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg r) (hκ.core_mem s).1,
    mul_le_one₀ (Real.smoothTransition.le_one r) (hκ.core_mem s).1 (hκ.core_mem s).2⟩

/-- The integrand of the shift is smooth in the parameter, the place and the sheet. -/
theorem contDiff_shift_integrand (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
      sheetSpacing Ψ J h (Real.smoothTransition q.1.1 * κ q.2) q.1.2 - h q.1.2.1 := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h2 := contDiff_sheetSpacing hΨ hh (E := ℝ × ℝ) (c := fun x => Real.smoothTransition x.1 * κ x.2)
    ((ht.comp contDiff_fst).mul (hκ.contDiff_core.comp contDiff_snd)) fun x => transition_mul_mem hκ _ _
  have h3 : ContDiff ℝ ∞ fun q : (ℝ × (ℝ × ℝ)) × ℝ => ((q.1.1, q.2), q.1.2) :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  have h4 : ContDiff ℝ ∞ fun q : (ℝ × (ℝ × ℝ)) × ℝ => q.1.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  exact (h2.comp h3).sub (hh.comp h4)

/-- The shift is smooth in the parameter, the place and the sheet. -/
theorem contDiff_sheetShift (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun q : (ℝ × (ℝ × ℝ)) × ℝ => sheetShift Ψ J h κ (Real.smoothTransition q.1.1) q.1.2 q.2 :=
  ParameterIntegral.contDiff_primitive (contDiff_shift_integrand hΨ hκ hh)

/-- The ribbon map is smooth in the parameter and in the point. -/
theorem contDiff_ribbon (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) :
    ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => ribbon Ψ J h κ χ (Real.smoothTransition p.1) p.2 := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hr : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => p.1 := contDiff_fst
  have hu : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => p.2.2 / h p.2.1.1 :=
    hy.div (hh.comp hu.fst) fun p => (hh0 _).ne'
  have hc := (ht.comp hr).mul (hκ.contDiff_core.comp hs)
  have hv := hΨ.contDiff.comp (hc.prodMk hu)
  have hN : ContDiff ℝ ∞ fun q : (ℝ × (ℝ × ℝ)) × ℝ => q.2 * h q.1.2.1 + χ (q.2 * h q.1.2.1) *
      sheetShift Ψ J h κ (Real.smoothTransition q.1.1) q.1.2 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × (ℝ × ℝ)) × ℝ => q.2 * h q.1.2.1 :=
      contDiff_snd.mul (hh.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
    exact h1.add ((hκ.contDiff_outer.comp h1).mul (contDiff_sheetShift hΨ hκ hh))
  exact hv.prodMk (hN.comp ((hr.prodMk hv).prodMk hs))

end PlasmaEnergy
