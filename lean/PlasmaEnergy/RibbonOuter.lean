-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.PlaneEnergy
public import PlasmaEnergy.OuterEnergy
public import PlasmaEnergy.RibbonGeometry

public section

/-!
# The energy density outside the ribbon

Outside the ribbon the plasma moves in the direction `y` only, by a small amount.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {vert : Bool} {L₀ L₁ H : ℝ} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ y₂ : ℝ}

theorem exists_transition_eq {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ r, Real.smoothTransition r = τ := by
  have h1 := intermediate_value_Icc (zero_le_one (α := ℝ)) Real.smoothTransition.continuous.continuousOn
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h1
  obtain ⟨r, -, hr⟩ := h1 hτ
  exact ⟨r, hr⟩

theorem contDiff_outerShift (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₁ y₂) (hh : ContDiff ℝ ∞ h) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (outerShift Ψ J h κ τ) := by
  obtain ⟨r, rfl⟩ := exists_transition_eq hτ
  exact (contDiff_sheetShift hΨ hκ hh).comp
    (((contDiff_const (c := r)).prodMk contDiff_id).prodMk (contDiff_const (c := (1 : ℝ))))

/-- Outside the ribbon the map moves the points in the direction `y` only, near every point. -/
theorem ribbon_outer_eventuallyEq (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₁ y₂) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) (τ : ℝ) {u : ℝ × ℝ} {y : ℝ} (hy : h u.1 < |y|) :
    ∃ ε : ℝ, |ε| = 1 ∧ ribbon Ψ J h κ χ τ =ᶠ[nhds (u, y)]
      fun p => (p.1, p.2 + ε * (χ p.2 * outerShift Ψ J h κ τ p.1)) := by
  have hc : Continuous fun p : (ℝ × ℝ) × ℝ => h p.1.1 := hh.continuous.comp (by fun_prop)
  have hyu := (hh0 u.1).trans hy
  rcases le_or_gt 0 y with h1 | h1
  · rw [abs_of_nonneg h1] at hy
    refine ⟨1, abs_one, ?_⟩
    filter_upwards [(isOpen_lt hc continuous_snd).mem_nhds (show h u.1 < y from hy)] with p hp
    have hp' : h p.1.1 ≤ p.2 := le_of_lt hp
    rw [← Prod.mk.eta (p := p), ribbon_above hΨ hκ hh0 hp', one_mul]
  · rw [abs_of_neg h1] at hy
    refine ⟨-1, by simp, ?_⟩
    filter_upwards [(isOpen_lt hc continuous_snd.neg).mem_nhds (show h u.1 < -y from hy)] with p hp
    have hp' : h p.1.1 ≤ -p.2 := le_of_lt hp
    have h2 := ribbon_neg (Ψ := Ψ) (J := J) (h := h) hκ τ p.1 (-p.2)
    rw [neg_neg, Prod.mk.eta, ribbon_above hΨ hκ hh0 hp', hκ.outer_even] at h2
    rw [h2]
    ext <;> simp
    ring

/-- Outside the ribbon the energy density is at most of second order in the displacement. -/
theorem localW_ribbon_outer_le (hS : P.IsStraight vert L₀ L₁ H) (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₁ y₂) (hh : ContDiff ℝ ∞ h) (hh0 : ∀ q, 0 < h q) {K : Set Space} {C : ℝ}
    (hC : ∀ a ∈ K, ∀ x v : Space, ∀ j ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ k : ℝ,
      P.potential x = P.potential a → P.totalPressure x = P.totalPressure a →
      ‖v‖ ^ 2 = ‖P.field a‖ ^ 2 * (1 + k ^ 2) → P.w a x v j ≤ C * ((j - 1) ^ 2 + k ^ 2))
    (hC0 : 0 ≤ C) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ} (hu : height vert u ∈ Icc 0 H) {y m : ℝ}
    (hy : h u.1 < |y|) (hK : place vert y₀ (u, y) ∈ K) (hm : |deriv χ y| * |outerShift Ψ J h κ τ u| ≤ m)
    (hm2 : m ≤ 1 / 2) (hm' : |fderiv ℝ (outerShift Ψ J h κ τ) u (0, 1)| ≤ m) :
    localW P vert y₀ (ribbon Ψ J h κ χ τ) (u, y) ≤ C * (2 * m ^ 2) := by
  obtain ⟨ε, hε, hF⟩ := ribbon_outer_eventuallyEq hΨ hκ hh hh0 τ hy
  set δ := outerShift Ψ J h κ τ with hδ
  have dδ : HasFDerivAt δ (fderiv ℝ δ u) u := ((contDiff_outerShift hΨ hκ hh hτ).differentiable (by simp) u).hasFDerivAt
  have dχ : HasDerivAt χ (deriv χ y) y := (hκ.contDiff_outer.differentiable (by simp) y).hasDerivAt
  have d1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => δ p.1)
      ((fderiv ℝ δ u).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) (u, y) :=
    HasFDerivAt.comp (g := δ) (u, y) dδ hasFDerivAt_fst
  have d2 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => χ p.2)
      ((deriv χ y) • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) (u, y) :=
    dχ.comp_hasFDerivAt (h₂ := χ) (u, y) hasFDerivAt_snd
  have d3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, y))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, y))).add ((d2.mul d1).const_mul ε))
  have hD : fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y) = _ := (d3.congr_of_eventuallyEq hF).fderiv
  set A := fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y) with hA
  have a1 : ∀ p, A p = (p.1, p.2 + ε * (χ y * fderiv ℝ δ u p.1 + δ u * (deriv χ y * p.2))) := by
    intro p; rw [hD]; simp; ring
  have a2 : A ((0, 1), 0) = ((0, 1), ε * (χ y * fderiv ℝ δ u (0, 1))) := by rw [a1]; simp
  have a3 : A.det = 1 + ε * (δ u * deriv χ y) := by
    have h0 : fderiv ℝ δ u ((0 : ℝ), (0 : ℝ)) = 0 := map_zero _
    rw [det_plane_real_of_fst A fun p => by rw [a1]]
    rw [a1]; simp [h0]
  have hval : ribbon Ψ J h κ χ τ (u, y) = (u, y + ε * (χ y * δ u)) := hF.self_of_nhds
  have hR := hS.region_eq
  have ha : place vert y₀ (u, y) ∈ P.region.carrier := by rw [hR, place_mem_iff]; exact hu
  have hx : place vert y₀ (u, y + ε * (χ y * δ u)) ∈ P.region.carrier := by rw [hR, place_mem_iff]; exact hu
  obtain ⟨e1, -, e3⟩ := hS.height_eq hx ha (by rw [place_height, place_height])
  obtain ⟨b1, b2⟩ := hS.field_eq ha
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm'
  have j1 : |ε * (δ u * deriv χ y)| ≤ m := by
    rw [abs_mul, hε, one_mul, abs_mul, mul_comm]; exact hm
  have hnorm : ∀ k : ℝ, ‖axes vert ((0, 1), k)‖ ^ 2 = 1 + k ^ 2 := by
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    cases vert <;> simp [axes, Fin.sum_univ_three] <;> ring
  have key := hC _ hK (place vert y₀ (u, y + ε * (χ y * δ u)))
    (axes vert (P.strength vert (place vert y₀ (u, y)) • ((0, 1), ε * (χ y * fderiv ℝ δ u (0, 1)))))
    (1 + ε * (δ u * deriv χ y)) ⟨by linarith [(abs_le.1 j1).1], by linarith [(abs_le.1 j1).2]⟩
    (ε * (χ y * fderiv ℝ δ u (0, 1))) e3 e1 (by
      rw [b1, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, hnorm, hnorm]; simp)
  rw [localW, ← hA, a2, a3, hval]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have k1 : |ε * (χ y * fderiv ℝ δ u (0, 1))| ≤ m := by
    rw [abs_mul, hε, one_mul, abs_mul, abs_of_nonneg (hκ.outer_mem y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hκ.outer_mem y).2).trans hm'
  have s1 := pow_le_pow_left₀ (abs_nonneg _) j1 2
  have s2 := pow_le_pow_left₀ (abs_nonneg _) k1 2
  rw [sq_abs] at s1 s2
  have e4 : 1 + ε * (δ u * deriv χ y) - 1 = ε * (δ u * deriv χ y) := by ring
  rw [e4]
  linarith

end PlasmaEnergy
