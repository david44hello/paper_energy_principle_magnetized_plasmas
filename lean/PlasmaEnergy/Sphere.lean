-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Defs
public import PlasmaEnergy.HorizontalCurve

public section

/-!
# Lemma 14: shortest curves between the ends of a helix

The map `(u, z) ↦ (1 + k²|u|²)^(-1/2) (e^{ikz}, k u)` sends space into the unit sphere of `ℂ²`. It shows that a helix
that makes at most half a turn is a shortest curve for the length `∫ (1 + k² r²)^(-1/2) dl`.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace Sphere

/-- A continuous function whose derivative is at most `G` off a countable set grows at most by the integral of `G`. -/
theorem sub_le_integral {A G : ℝ → ℝ} {T C : ℝ} {S : Set ℝ} (hT : 0 ≤ T) (hS : S.Countable)
    (hA : ContinuousOn A (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, t ∉ S → DifferentiableAt ℝ A t ∧ |deriv A t| ≤ G t ∧ G t ≤ C)
    (hG : IntervalIntegrable G volume 0 T) : A T - A 0 ≤ ∫ t in (0 : ℝ)..T, G t := by
  have h1 : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T ∧ t ∉ S := by
    have h2 : (S ∪ {0, T}).Countable := hS.union (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (h2.ae_notMem volume)] with t ht hn
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm hn.2.1), lt_of_le_of_ne ht.2 hn.2.2⟩, hn.1⟩
  have h3 : IntervalIntegrable (deriv A) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine IntegrableOn.of_bound (by simp) (measurable_deriv A).aestronglyMeasurable C ?_
    filter_upwards [h1] with t ht
    exact (hd t ht.1 ht.2).2.1.trans (hd t ht.1 ht.2).2.2
  rw [← integral_eq_of_hasDerivAt_off_countable_of_le A (deriv A) hT hS hA
    (fun t ht => (hd t ht.1 ht.2).1.hasDerivAt) h3]
  refine intervalIntegral.integral_mono_ae_restrict hT h3 hG ?_
  filter_upwards [h1] with t ht using (le_abs_self _).trans (hd t ht.1 ht.2).2.1

/-- The speed of a piecewise smooth curve is integrable. -/
theorem intervalIntegrable_norm_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}
    (hT : 0 ≤ T) {w : ℝ → E} (hw : PiecewiseSmooth T w) : IntervalIntegrable (fun t => ‖deriv w t‖) volume 0 T := by
  obtain ⟨S, hS, C, hC⟩ := HorizontalCurve.exists_countable_of_piecewiseSmooth hw
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine IntegrableOn.of_bound (by simp) (stronglyMeasurable_deriv w).norm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hS.ae_notMem volume)] with t ht hn
  rw [norm_norm]
  exact (hC t ht hn).2

/-- A smooth function of a piecewise smooth curve is piecewise smooth. -/
theorem piecewiseSmooth_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {x : ℝ → E} (hx : PiecewiseSmooth T x) {Φ : E → F} (hΦ : ContDiff ℝ ∞ Φ) :
    PiecewiseSmooth T fun t => Φ (x t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨g, hg, he⟩ := hx.1 t ht
    exact ⟨fun r => Φ (g r), hΦ.comp hg, he.mono fun r hr => by simp only [hr]⟩
  · obtain ⟨g, hg, he⟩ := hx.2 t ht
    exact ⟨fun r => Φ (g r), hΦ.comp hg, he.mono fun r hr => by simp only [hr]⟩

/-- On the unit sphere the velocity is orthogonal to the position. -/
theorem inner_velocity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ℝ → E} {w' : E} {t : ℝ}
    (hw : HasDerivAt w w' t) (h1 : ∀ᶠ r in 𝓝 t, ‖w r‖ = 1) : inner ℝ (w t) w' = 0 := by
  have h2 := hw.norm_sq
  have h3 : HasDerivAt (fun r => ‖w r‖ ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (h1.mono fun r hr => by simp only [hr]; norm_num)
  linarith [h2.unique h3]

end Sphere

open Sphere

/-- A piecewise smooth curve on the unit sphere is at least as long as the angle between its ends. -/
theorem arccos_le_length {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}
    (hT : 0 < T) {w : ℝ → E} (hc : ContinuousOn w (Icc 0 T)) (hw : PiecewiseSmooth T w)
    (h1 : ∀ t ∈ Icc 0 T, ‖w t‖ = 1) : Real.arccos (inner ℝ (w 0) (w T)) ≤ ∫ t in (0 : ℝ)..T, ‖deriv w t‖ := by
  obtain ⟨S, hS, C, hC⟩ := HorizontalCurve.exists_countable_of_piecewiseSmooth hw
  have h0 : ‖w 0‖ = 1 := h1 0 ⟨le_rfl, hT.le⟩
  have key : ∀ ε ∈ Ioo (0 : ℝ) 1, Real.arccos ((1 - ε) * inner ℝ (w 0) (w T)) - Real.arccos (1 - ε) ≤
      ∫ t in (0 : ℝ)..T, ‖deriv w t‖ := by
    intro ε hε
    have h2 := sub_le_integral (A := fun t => Real.arccos ((1 - ε) * inner ℝ (w 0) (w t))) (C := C) hT.le hS
      (Real.continuous_arccos.comp_continuousOn (continuousOn_const.mul (continuousOn_const.inner hc)))
      (fun t ht hn => ?_) (intervalIntegrable_norm_deriv hT.le hw)
    · simpa [real_inner_self_eq_norm_sq, h0] using h2
    · obtain ⟨hd, hb⟩ := hC t ⟨ht.1.le, ht.2.le⟩ hn
      set u := inner ℝ (w 0) (w t) with hu
      set v := deriv w t with hv
      have hwt : ‖w t‖ = 1 := h1 t ⟨ht.1.le, ht.2.le⟩
      have hu1 : |u| ≤ 1 := by simpa [h0, hwt] using abs_real_inner_le_norm (w 0) (w t)
      have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu1
      have horth : inner ℝ (w t) v = 0 := inner_velocity hd.hasDerivAt
        (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr using h1 r hr)
      have hε1 : (1 - ε) ^ 2 < 1 := by nlinarith [hε.1, hε.2]
      have hpos : 0 < 1 - ((1 - ε) * u) ^ 2 := by nlinarith [sq_nonneg ((1 - ε)), sq_nonneg u]
      have hud : HasDerivAt (fun r => (1 - ε) * inner ℝ (w 0) (w r)) ((1 - ε) * inner ℝ (w 0) v) t := by
        have := ((hasDerivAt_const t (w 0)).inner ℝ hd.hasDerivAt).const_mul (1 - ε)
        simpa using this
      have hne : (1 - ε) * u ≠ -1 ∧ (1 - ε) * u ≠ 1 :=
        ⟨fun h => by rw [h] at hpos; norm_num at hpos, fun h => by rw [h] at hpos; norm_num at hpos⟩
      have hA := (Real.hasDerivAt_arccos hne.1 hne.2).comp t hud
      refine ⟨hA.differentiableAt, ?_, hb⟩
      have hA' : deriv (fun r => Real.arccos ((1 - ε) * inner ℝ (w 0) (w r))) t =
          -(1 / √(1 - ((1 - ε) * u) ^ 2)) * ((1 - ε) * inner ℝ (w 0) v) := hA.deriv
      rw [hA']
      have h3 : inner ℝ (w 0) v = inner ℝ (w 0 - u • w t) v := by
        rw [inner_sub_left, inner_smul_left, horth]; simp
      have h4 : ‖w 0 - u • w t‖ ^ 2 = 1 - u ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, h0, hwt, ← hu, Real.norm_eq_abs, mul_one, sq_abs]; ring
      have h5 : (inner ℝ (w 0) v) ^ 2 ≤ (1 - u ^ 2) * ‖v‖ ^ 2 := by
        rw [h3, ← h4, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ (Real.sqrt_pos.2 hpos)]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
      have h6 : (1 - ε) ^ 2 * (inner ℝ (w 0) v) ^ 2 ≤ (1 - ε) ^ 2 * ((1 - u ^ 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      have h7 : (1 - ε) ^ 2 * (1 - u ^ 2) ≤ 1 - ((1 - ε) * u) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖v‖)]
  have hlim : Tendsto (fun ε : ℝ => Real.arccos ((1 - ε) * inner ℝ (w 0) (w T)) - Real.arccos (1 - ε)) (𝓝[>] 0)
      (𝓝 (Real.arccos (inner ℝ (w 0) (w T)))) := by
    have h2 : Continuous fun ε : ℝ => Real.arccos ((1 - ε) * inner ℝ (w 0) (w T)) - Real.arccos (1 - ε) :=
      (Real.continuous_arccos.comp (by fun_prop)).sub (Real.continuous_arccos.comp (by fun_prop))
    have h3 := h2.tendsto 0
    simp only [sub_zero, one_mul, Real.arccos_one] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using key ε hε

namespace Sphere

/-- The vector `(e^{ikz}, k u)`. -/
noncomputable def lift (k : ℝ) (x : Space) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (k * x 2), Real.sin (k * x 2), k * x 0, k * x 1]

/-- The map into the unit sphere. -/
noncomputable def toSphere (k : ℝ) (x : Space) : EuclideanSpace ℝ (Fin 4) :=
  (√(1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹ • lift k x

theorem factor_pos (k : ℝ) (x : Space) : 0 < 1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by positivity

theorem contDiff_lift (k : ℝ) : ContDiff ℝ ∞ (lift k) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun x : Space => Real.cos (k * x 2)
    fun_prop
  · show ContDiff ℝ ∞ fun x : Space => Real.sin (k * x 2)
    fun_prop
  · show ContDiff ℝ ∞ fun x : Space => k * x 0
    fun_prop
  · show ContDiff ℝ ∞ fun x : Space => k * x 1
    fun_prop

theorem contDiff_factor (k : ℝ) : ContDiff ℝ ∞ fun x : Space => (√(1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹ := by
  have h1 : ContDiff ℝ ∞ fun x : Space => 1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by fun_prop
  exact (h1.sqrt fun x => (factor_pos k x).ne').inv fun x => (Real.sqrt_pos.2 (factor_pos k x)).ne'

theorem norm_lift_sq (k : ℝ) (x : Space) : ‖lift k x‖ ^ 2 = 1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [lift, Real.norm_eq_abs, sq_abs]
  show Real.cos (k * x 2) ^ 2 + Real.sin (k * x 2) ^ 2 + (k * x 0) ^ 2 + (k * x 1) ^ 2 = _
  linear_combination Real.sin_sq_add_cos_sq (k * x 2)

theorem norm_toSphere (k : ℝ) (x : Space) : ‖toSphere k x‖ = 1 := by
  have h1 := Real.sqrt_pos.2 (factor_pos k x)
  have h2 : ‖lift k x‖ = √(1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) := by
    rw [← norm_lift_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [toSphere, norm_smul, h2, norm_inv, Real.norm_eq_abs, abs_of_pos h1, inv_mul_cancel₀ h1.ne']

/-- The derivative of the lift of a curve. -/
theorem norm_deriv_lift {k t : ℝ} {x : ℝ → Space} {x' : Space} (hx : HasDerivAt x x' t) :
    ∃ v, HasDerivAt (fun r => lift k (x r)) v t ∧ ‖v‖ = |k| * ‖x'‖ := by
  have hi : ∀ i : Fin 3, HasDerivAt (fun r => x r i) (x' i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have h2 := (hi 2).const_mul k
  refine ⟨!₂[-Real.sin (k * x t 2) * (k * x' 2), Real.cos (k * x t 2) * (k * x' 2), k * x' 0, k * x' 1], ?_, ?_⟩
  · have h1 : HasDerivAt (fun r => ![Real.cos (k * x r 2), Real.sin (k * x r 2), k * x r 0, k * x r 1])
        ![-Real.sin (k * x t 2) * (k * x' 2), Real.cos (k * x t 2) * (k * x' 2), k * x' 0, k * x' 1] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact h2.cos
      · exact h2.sin
      · exact (hi 0).const_mul k
      · exact (hi 1).const_mul k
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h1
  · rw [← abs_of_nonneg (norm_nonneg x'), ← abs_mul, ← abs_of_nonneg (norm_nonneg (_ : EuclideanSpace ℝ (Fin 4))),
      ← sq_eq_sq_iff_abs_eq_abs, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    show (-Real.sin (k * x t 2) * (k * x' 2)) ^ 2 + (Real.cos (k * x t 2) * (k * x' 2)) ^ 2 + (k * x' 0) ^ 2 +
      (k * x' 1) ^ 2 = _
    linear_combination (k * x' 2) ^ 2 * Real.sin_sq_add_cos_sq (k * x t 2)

/-- The map into the sphere changes lengths at most by the factor `|k| (1 + k² r²)^(-1/2)`. -/
theorem norm_deriv_toSphere_le {k t : ℝ} {x : ℝ → Space} {x' : Space} (hx : HasDerivAt x x' t) :
    ‖deriv (fun r => toSphere k (x r)) t‖ ≤ |k| * ((√(1 + k ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹ * ‖x'‖) := by
  obtain ⟨v, hv, hvn⟩ := norm_deriv_lift (k := k) hx
  have hf := (((contDiff_factor k).differentiable (by simp)) (x t)).hasFDerivAt.comp_hasDerivAt t hx
  set φ := (√(1 + k ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹ with hφ
  have hφ0 : 0 < φ := inv_pos.2 (Real.sqrt_pos.2 (factor_pos k (x t)))
  have hw := hf.smul hv
  have hw' : HasDerivAt (fun r => toSphere k (x r)) _ t := hw
  have horth := inner_velocity hw' (Eventually.of_forall fun r => norm_toSphere k (x r))
  rw [hw'.deriv]
  set f' := (fderiv ℝ (fun x : Space => (√(1 + k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)))⁻¹) (x t)) x' with hf'
  simp only [Function.comp] at horth ⊢
  set w' := φ • v + f' • lift k (x t) with hw'def
  have h1 : inner ℝ w' (lift k (x t)) = 0 := by
    have h2 : inner ℝ (φ • lift k (x t)) w' = 0 := horth
    rw [inner_smul_left, mul_eq_zero] at h2
    rw [real_inner_comm]
    exact h2.resolve_left (by simpa using hφ0.ne')
  have h3 : ‖w'‖ ^ 2 ≤ ‖w'‖ * (φ * ‖v‖) := by
    calc ‖w'‖ ^ 2 = inner ℝ w' (φ • v + f' • lift k (x t)) := by rw [← hw'def, real_inner_self_eq_norm_sq]
      _ = φ * inner ℝ w' v := by rw [inner_add_right, inner_smul_right, inner_smul_right, h1]; ring
      _ ≤ φ * (‖w'‖ * ‖v‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hφ0.le
      _ = _ := by ring
  have h4 : ‖w'‖ ≤ φ * ‖v‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w') with h | h
    · rw [← h]; positivity
    · rw [sq] at h3; exact le_of_mul_le_mul_left h3 h
  calc ‖w'‖ ≤ φ * ‖v‖ := h4
    _ = |k| * (φ * ‖x'‖) := by rw [hvn]; ring

end Sphere

/-- **Lemma 14.** Let `|k| L ≤ π`. Every piecewise smooth curve between the ends of the helix `r = a`, `φ = φ₀ + k z`,
`0 ≤ z ≤ L`, has at least the length `L`, measured by `∫ (1 + k² r²)^(-1/2) dl`. -/
theorem helix_le_length {k L T a φ₀ : ℝ} (hL : 0 ≤ L) (hk : |k| * L ≤ Real.pi) (hT : 0 < T) {x : ℝ → Space}
    (hc : ContinuousOn x (Icc 0 T)) (hx : PiecewiseSmooth T x)
    (h0 : x 0 = !₂[a * Real.cos φ₀, a * Real.sin φ₀, 0])
    (hT' : x T = !₂[a * Real.cos (φ₀ + k * L), a * Real.sin (φ₀ + k * L), L]) :
    L ≤ ∫ t in (0 : ℝ)..T, (√(1 + k ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹ * ‖deriv x t‖ := by
  obtain ⟨S, hS, C, hC⟩ := HorizontalCurve.exists_countable_of_piecewiseSmooth hx
  have hfac : ContinuousOn (fun t => (√(1 + k ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹) (Icc 0 T) :=
    (contDiff_factor k).continuous.comp_continuousOn hc
  have hG : IntervalIntegrable (fun t => (√(1 + k ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹ * ‖deriv x t‖) volume 0 T :=
    (intervalIntegrable_norm_deriv hT.le hx).continuousOn_mul (by rwa [uIcc_of_le hT.le])
  rcases eq_or_ne k 0 with rfl | hk0
  · have h1 := sub_le_integral (A := fun t => x t 2) (G := fun t => (√(1 + (0 : ℝ) ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹ *
      ‖deriv x t‖) (C := C) hT.le hS
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn hc) (fun t ht hn => ?_) hG
    · simp only [h0, hT'] at h1
      simpa using h1
    · obtain ⟨hd, hb⟩ := hC t ⟨ht.1.le, ht.2.le⟩ hn
      have h2 : HasDerivAt (fun r => x r 2) (deriv x t 2) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      refine ⟨h2.differentiableAt, ?_, by simpa using hb⟩
      rw [h2.deriv]
      simpa using PiLp.norm_apply_le (deriv x t) 2
  · have hw : PiecewiseSmooth T fun t => toSphere k (x t) :=
      piecewiseSmooth_comp hx ((contDiff_factor k).smul (contDiff_lift k))
    have hwc : ContinuousOn (fun t => toSphere k (x t)) (Icc 0 T) :=
      ((contDiff_factor k).smul (contDiff_lift k)).continuous.comp_continuousOn hc
    have h1 := arccos_le_length hT hwc hw fun t _ => norm_toSphere k (x t)
    have h2 : inner ℝ (toSphere k (x 0)) (toSphere k (x T)) = Real.cos (|k| * L) := by
      have e0 : x 0 0 ^ 2 + x 0 1 ^ 2 = a ^ 2 := by
        rw [h0]
        show (a * Real.cos φ₀) ^ 2 + (a * Real.sin φ₀) ^ 2 = a ^ 2
        linear_combination a ^ 2 * Real.sin_sq_add_cos_sq φ₀
      have eT : x T 0 ^ 2 + x T 1 ^ 2 = a ^ 2 := by
        rw [hT']
        show (a * Real.cos (φ₀ + k * L)) ^ 2 + (a * Real.sin (φ₀ + k * L)) ^ 2 = a ^ 2
        linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (φ₀ + k * L)
      have hq : 0 < 1 + k ^ 2 * a ^ 2 := by positivity
      have h3 : inner ℝ (lift k (x 0)) (lift k (x T)) = (1 + k ^ 2 * a ^ 2) * Real.cos (|k| * L) := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp only [h0, hT', lift, RCLike.inner_apply, conj_trivial]
        show Real.cos (k * L) * Real.cos (k * 0) + Real.sin (k * L) * Real.sin (k * 0) +
          k * (a * Real.cos (φ₀ + k * L)) * (k * (a * Real.cos φ₀)) +
          k * (a * Real.sin (φ₀ + k * L)) * (k * (a * Real.sin φ₀)) = _
        have h4 : Real.cos (|k| * L) = Real.cos (k * L) := by
          rcases abs_choice k with h | h <;> rw [h]
          rw [neg_mul, Real.cos_neg]
        have h5 : Real.cos (k * L) = Real.cos (φ₀ + k * L) * Real.cos φ₀ + Real.sin (φ₀ + k * L) * Real.sin φ₀ := by
          rw [← Real.cos_sub]; congr 1; ring
        rw [h4, mul_zero, Real.cos_zero, Real.sin_zero]
        linear_combination (-(k ^ 2 * a ^ 2)) * h5
      rw [toSphere, toSphere, inner_smul_left, inner_smul_right, h3, e0, eT]
      simp only [conj_trivial]
      have h6 : (√(1 + k ^ 2 * a ^ 2))⁻¹ * (√(1 + k ^ 2 * a ^ 2))⁻¹ = (1 + k ^ 2 * a ^ 2)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hq.le]
      rw [← mul_assoc, h6, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
    rw [h2, Real.arccos_cos (by positivity) hk] at h1
    have h3 : ∫ t in (0 : ℝ)..T, ‖deriv (fun r => toSphere k (x r)) t‖ ≤
        ∫ t in (0 : ℝ)..T, |k| * ((√(1 + k ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹ * ‖deriv x t‖) := by
      refine intervalIntegral.integral_mono_ae_restrict hT.le (intervalIntegrable_norm_deriv hT.le hw) (hG.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hS.ae_notMem volume)] with t ht hn
      exact norm_deriv_toSphere_le (hC t ht hn).1.hasDerivAt
    rw [intervalIntegral.integral_const_mul] at h3
    exact le_of_mul_le_mul_left (h1.trans h3) (abs_pos.2 hk0)

/-- **Lemma 14**, the case of equality: the helix itself has the length `L`. -/
theorem helix_length_eq (k L a φ₀ : ℝ) :
    ∫ t in (0 : ℝ)..L, (√(1 + k ^ 2 * ((!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space) 0 ^ 2 +
        (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space) 1 ^ 2)))⁻¹ *
      ‖deriv (fun t : ℝ => (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space)) t‖ = L := by
  have hq : 0 < 1 + k ^ 2 * a ^ 2 := by positivity
  have h1 : ∀ t : ℝ, (√(1 + k ^ 2 * ((!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space) 0 ^ 2 +
        (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space) 1 ^ 2)))⁻¹ *
      ‖deriv (fun t : ℝ => (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space)) t‖ = 1 := by
    intro t
    have hi : HasDerivAt (fun t : ℝ => φ₀ + k * t) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add φ₀
    have h2 : HasDerivAt (fun t : ℝ => ![a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t])
        ![a * (-Real.sin (φ₀ + k * t) * k), a * (Real.cos (φ₀ + k * t) * k), 1] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hi.cos.const_mul a
      · exact hi.sin.const_mul a
      · exact hasDerivAt_id t
    have h3 : HasDerivAt (fun t : ℝ => (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space))
        !₂[a * (-Real.sin (φ₀ + k * t) * k), a * (Real.cos (φ₀ + k * t) * k), 1] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h2
    rw [h3.deriv]
    have h4 : ‖(!₂[a * (-Real.sin (φ₀ + k * t) * k), a * (Real.cos (φ₀ + k * t) * k), 1] : Space)‖ =
        √(1 + k ^ 2 * a ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      congr 1
      simp only [Real.norm_eq_abs, sq_abs]
      show (a * (-Real.sin (φ₀ + k * t) * k)) ^ 2 + (a * (Real.cos (φ₀ + k * t) * k)) ^ 2 + 1 ^ 2 = _
      linear_combination (a * k) ^ 2 * Real.sin_sq_add_cos_sq (φ₀ + k * t)
    have h5 : (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space) 0 ^ 2 +
        (!₂[a * Real.cos (φ₀ + k * t), a * Real.sin (φ₀ + k * t), t] : Space) 1 ^ 2 = a ^ 2 := by
      show (a * Real.cos (φ₀ + k * t)) ^ 2 + (a * Real.sin (φ₀ + k * t)) ^ 2 = a ^ 2
      linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (φ₀ + k * t)
    rw [h4, h5, inv_mul_cancel₀ (Real.sqrt_pos.2 hq).ne']
  simp only [h1]
  simp

end PlasmaEnergy
