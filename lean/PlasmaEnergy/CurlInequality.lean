-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Curl
public import PlasmaEnergy.TravelTime

public section

/-!
# An inequality for the curl in the box of Proposition 18

For a field in the box `[0, 2π] × [-π, π] × [0, π]` without tangential component on the walls the integral of `|∇ × a|²` is
at least `√2` times the absolute value of the integral of `a · ∇ × a`. The proof uses the Fourier series in the two
directions of length `2π`.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

namespace CurlInequality

/-! ## Functions on an interval of length `π` -/

/-- The plane of the complex numbers as a plane in space. -/
noncomputable def complexToSpace : ℂ →L[ℝ] Space :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) + Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

theorem norm_complexToSpace_sq (c : ℂ) : ‖complexToSpace c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp [complexToSpace]
  ring

theorem continuousOn_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {s : Set ℝ} (hf : ∀ z ∈ s, HasDerivWithinAt f (f' z) s z) : ContinuousOn f s := fun z hz =>
  (hf z hz).continuousWithinAt

end CurlInequality

open CurlInequality

/-- Wirtinger's inequality on an interval of length `π` for a function that vanishes at both ends. -/
theorem wirtinger_zero_ends {f f' : ℝ → ℂ} (hf : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt f (f' z) (Icc 0 Real.pi) z)
    (hf' : ContinuousOn f' (Icc 0 Real.pi)) (h0 : f 0 = 0) (hπ : f Real.pi = 0) :
    ∫ z in (0 : ℝ)..Real.pi, ‖f z‖ ^ 2 ≤ ∫ z in (0 : ℝ)..Real.pi, ‖f' z‖ ^ 2 := by
  have h1 := integral_sq_le_of_travelTime (T := Real.pi) (μ := 1) Real.pi_pos zero_le_one (by simp)
    (ξ := fun z => complexToSpace (f z)) (ξ' := fun z => complexToSpace (f' z))
    (fun t ht => complexToSpace.hasFDerivAt.comp_hasDerivWithinAt t (hf t ht))
    (complexToSpace.continuous.comp_continuousOn hf') (by simp [h0]) (by simp [hπ])
  simpa only [norm_complexToSpace_sq, one_mul] using h1

namespace CurlInequality

theorem memLp_two_of_continuousOn {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz using hC z (Ioc_subset_Icc_self hz)

/-- Wirtinger's inequality for a function with equal values at the ends of an interval of length `π` and with mean
value zero. -/
theorem wirtinger_mean_zero {f f' : ℝ → ℂ} (hf : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt f (f' z) (Icc 0 Real.pi) z)
    (hf' : ContinuousOn f' (Icc 0 Real.pi)) (h0 : f Real.pi = f 0) (hm : ∫ z in (0 : ℝ)..Real.pi, f z = 0) :
    4 * ∫ z in (0 : ℝ)..Real.pi, ‖f z‖ ^ 2 ≤ ∫ z in (0 : ℝ)..Real.pi, ‖f' z‖ ^ 2 := by
  have hc := continuousOn_of_hasDerivWithinAt hf
  have s1 := hasSum_sq_fourierCoeffOn Real.pi_pos (memLp_two_of_continuousOn hc)
  have s2 := hasSum_sq_fourierCoeffOn Real.pi_pos (memLp_two_of_continuousOn hf')
  have h1 : ∀ n : ℤ, 4 * ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2 ≤ ‖fourierCoeffOn Real.pi_pos f' n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h2 : fourierCoeffOn Real.pi_pos f 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp [hm]
      rw [h2]
      simp
    · rw [fourierCoeffOn_of_hasDerivAt_Ioo Real.pi_pos hn (by rwa [uIcc_of_le Real.pi_pos.le])
        (fun x hx => ?_) (hf'.intervalIntegrable_of_Icc Real.pi_pos.le), h0]
      · have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have h4 : ‖(1 / (-2 * (Real.pi : ℂ) * Complex.I * n) * (fourier (-n) ((0 : ℝ) : AddCircle (Real.pi - 0)) *
            (f 0 - f 0) - ((Real.pi : ℂ) - (0 : ℝ)) * fourierCoeffOn Real.pi_pos f' n) : ℂ)‖
            = 1 / (2 * |(n : ℝ)|) * ‖fourierCoeffOn Real.pi_pos f' n‖ := by
          rw [sub_self, mul_zero, zero_sub, norm_mul, norm_neg, norm_mul, norm_div, norm_mul, norm_mul, norm_mul]
          simp only [Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
            Complex.norm_I, norm_one, norm_neg, Complex.norm_ofNat, Complex.norm_intCast]
          have := Real.pi_pos.ne'
          field_simp
        rw [h4, mul_pow]
        have h5 : (1 / (2 * |(n : ℝ)|)) ^ 2 ≤ 1 / 4 := by
          rw [div_pow, one_pow]
          exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖fourierCoeffOn Real.pi_pos f' n‖)]
      · rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hx
        exact (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have h2 := hasSum_le h1 (s1.mul_left 4) s2
  rw [sub_zero, smul_eq_mul, smul_eq_mul] at h2
  have h3 : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
  refine le_of_mul_le_mul_left ?_ h3
  linarith

end CurlInequality

/-- Two real functions on an interval of length `π` that vanish at both ends: the closed curve `(f, g)` encloses at most
the area that belongs to its energy. -/
theorem area_le_energy {f g f' g' : ℝ → ℝ} (hf : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt f (f' z) (Icc 0 Real.pi) z)
    (hg : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt g (g' z) (Icc 0 Real.pi) z) (hf' : ContinuousOn f' (Icc 0 Real.pi))
    (hg' : ContinuousOn g' (Icc 0 Real.pi)) (f0 : f 0 = 0) (g0 : g 0 = 0) (fπ : f Real.pi = 0) (gπ : g Real.pi = 0) :
    2 * |∫ z in (0 : ℝ)..Real.pi, (g z * f' z - f z * g' z)| ≤ ∫ z in (0 : ℝ)..Real.pi, (f' z ^ 2 + g' z ^ 2) := by
  have hπ := Real.pi_pos
  have cf := continuousOn_of_hasDerivWithinAt hf
  have cg := continuousOn_of_hasDerivWithinAt hg
  set m : ℝ := Real.pi⁻¹ * ∫ z in (0 : ℝ)..Real.pi, g z with hm
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc 0 Real.pi) → IntervalIntegrable h volume 0 Real.pi := fun hh =>
    hh.intervalIntegrable_of_Icc hπ.le
  have j1 : IntervalIntegrable (fun z => g z * f' z - f z * g' z) volume 0 Real.pi :=
    ii ((cg.mul hf').sub (cf.mul hg'))
  have j2 : IntervalIntegrable (fun z => 2 * ((g z - m) * f' z)) volume 0 Real.pi :=
    ii (continuousOn_const.mul ((cg.sub continuousOn_const).mul hf'))
  have h1 : ∫ z in (0 : ℝ)..Real.pi, ((g z * f' z - f z * g' z) - 2 * ((g z - m) * f' z)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ.le (f := fun z => 2 * m * f z - f z * g z)
      ((continuousOn_const.mul cf).sub (cf.mul cg)) (fun z hz => ?_) (j1.sub j2)]
    · simp [f0, fπ]
    · have d1 := (hf z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      have d2 := (hg z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      convert (d1.const_mul (2 * m)).sub (d1.mul d2) using 1
      ring
  rw [intervalIntegral.integral_sub j1 j2] at h1
  rw [sub_eq_zero.1 h1]
  have h2 : 4 * ∫ z in (0 : ℝ)..Real.pi, (g z - m) ^ 2 ≤ ∫ z in (0 : ℝ)..Real.pi, g' z ^ 2 := by
    have h3 := wirtinger_mean_zero (f := fun z => ((g z - m : ℝ) : ℂ)) (f' := fun z => ((g' z : ℝ) : ℂ))
      (fun z hz => ((hg z hz).sub_const m).ofReal_comp) (Complex.continuous_ofReal.comp_continuousOn hg')
      (by simp [g0, gπ]) (by
        rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub (ii cg) intervalIntegrable_const,
          intervalIntegral.integral_const, hm]
        simp only [sub_zero, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hπ.ne', sub_self, Complex.ofReal_zero])
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h3
  have i1 : IntervalIntegrable (fun z => (g z - m) ^ 2) volume 0 Real.pi :=
    ii ((cg.sub (continuousOn_const (c := m))).pow 2)
  have i2 : IntervalIntegrable (fun z => f' z ^ 2) volume 0 Real.pi := ii (hf'.pow 2)
  have i3 : IntervalIntegrable (fun z => g' z ^ 2) volume 0 Real.pi := ii (hg'.pow 2)
  have h4 : 2 * |∫ z in (0 : ℝ)..Real.pi, 2 * ((g z - m) * f' z)| ≤
      ∫ z in (0 : ℝ)..Real.pi, (4 * (g z - m) ^ 2 + f' z ^ 2) := by
    have h5 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun z => 2 * ((g z - m) * f' z)) hπ.le
    have h6 : 2 * ∫ z in (0 : ℝ)..Real.pi, |2 * ((g z - m) * f' z)| ≤
        ∫ z in (0 : ℝ)..Real.pi, (4 * (g z - m) ^ 2 + f' z ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hπ.le
        (ii (continuousOn_const.mul (continuousOn_const.mul ((cg.sub continuousOn_const).mul hf')).abs))
        ((i1.const_mul 4).add i2) fun z _ => ?_
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [sq_nonneg (2 * |g z - m| - |f' z|), sq_abs (g z - m), sq_abs (f' z)]
    linarith
  rw [intervalIntegral.integral_add (i1.const_mul 4) i2, intervalIntegral.integral_const_mul (4 : ℝ)] at h4
  rw [intervalIntegral.integral_add i2 i3]
  linarith

namespace CurlInequality

/-- The pointwise estimate for one mode, multiplied by `k₁² + k₂²`. -/
theorem two_sq_add_sq (β r : ℂ) :
    √2 * ‖r * starRingEnd ℂ β + β * starRingEnd ℂ r‖ ≤ 2 * ‖β‖ ^ 2 + ‖r‖ ^ 2 := by
  have h1 : ‖r * starRingEnd ℂ β + β * starRingEnd ℂ r‖ ≤ 2 * (‖β‖ * ‖r‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    linarith [mul_comm ‖r‖ ‖β‖]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
  nlinarith [sq_nonneg (√2 * ‖β‖ - ‖r‖)]

end CurlInequality

/-- The inequality for one Fourier mode with the wave vector `(k₁, k₂) ≠ 0`. The functions `u`, `v`, `w` are the
coefficients of the three components of `a`, and `(I k₂ w - v', u' - I k₁ w, I k₁ v - I k₂ u)` are those of its curl. -/
theorem mode_inequality {k₁ k₂ : ℤ} (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) {u v w u' v' : ℝ → ℂ}
    (hu : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt u (u' z) (Icc 0 Real.pi) z)
    (hv : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt v (v' z) (Icc 0 Real.pi) z) (hu' : ContinuousOn u' (Icc 0 Real.pi))
    (hv' : ContinuousOn v' (Icc 0 Real.pi)) (hw : ContinuousOn w (Icc 0 Real.pi)) (u0 : u 0 = 0) (v0 : v 0 = 0)
    (uπ : u Real.pi = 0) (vπ : v Real.pi = 0) :
    √2 * ‖∫ z in (0 : ℝ)..Real.pi, (u z * starRingEnd ℂ (Complex.I * k₂ * w z - v' z)
        + v z * starRingEnd ℂ (u' z - Complex.I * k₁ * w z)
        + w z * starRingEnd ℂ (Complex.I * k₁ * v z - Complex.I * k₂ * u z))‖ ≤
      ∫ z in (0 : ℝ)..Real.pi, (‖Complex.I * k₂ * w z - v' z‖ ^ 2 + ‖u' z - Complex.I * k₁ * w z‖ ^ 2
        + ‖Complex.I * k₁ * v z - Complex.I * k₂ * u z‖ ^ 2) := by
  have hπ := Real.pi_pos
  have cu := continuousOn_of_hasDerivWithinAt hu
  have cv := continuousOn_of_hasDerivWithinAt hv
  have iiC : ∀ {h : ℝ → ℂ}, ContinuousOn h (Icc 0 Real.pi) → IntervalIntegrable h volume 0 Real.pi := fun hh =>
    hh.intervalIntegrable_of_Icc hπ.le
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc 0 Real.pi) → IntervalIntegrable h volume 0 Real.pi := fun hh =>
    hh.intervalIntegrable_of_Icc hπ.le
  have hstar : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  -- the wave number
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2 := ⟨_, rfl⟩
  have hKC : (K : ℂ) = (k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2 := by rw [hK]; push_cast; ring
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℤ) ≤ k₁ ^ 2 + k₂ ^ 2 := by
      rcases hk with hk | hk
      · have := pow_pos (abs_pos.2 hk) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg k₂]
      · have := pow_pos (abs_pos.2 hk) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg k₁]
    rw [hK]
    exact_mod_cast h1
  -- the components along and across the wave vector
  set α : ℝ → ℂ := fun z => k₁ * u z + k₂ * v z with hα
  set α' : ℝ → ℂ := fun z => k₁ * u' z + k₂ * v' z with hα'
  set β : ℝ → ℂ := fun z => -(k₂ * u z) + k₁ * v z with hβ
  set β' : ℝ → ℂ := fun z => -(k₂ * u' z) + k₁ * v' z with hβ'
  set r : ℝ → ℂ := fun z => α' z - Complex.I * K * w z with hr
  have dα : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt α (α' z) (Icc 0 Real.pi) z := fun z hz =>
    ((hu z hz).const_mul (k₁ : ℂ)).add ((hv z hz).const_mul (k₂ : ℂ))
  have dβ : ∀ z ∈ Icc 0 Real.pi, HasDerivWithinAt β (β' z) (Icc 0 Real.pi) z := fun z hz =>
    ((hu z hz).const_mul (k₂ : ℂ)).neg.add ((hv z hz).const_mul (k₁ : ℂ))
  have cα := continuousOn_of_hasDerivWithinAt dα
  have cβ := continuousOn_of_hasDerivWithinAt dβ
  have cα' : ContinuousOn α' (Icc 0 Real.pi) := (continuousOn_const.mul hu').add (continuousOn_const.mul hv')
  have cβ' : ContinuousOn β' (Icc 0 Real.pi) := (continuousOn_const.mul hu').neg.add (continuousOn_const.mul hv')
  have cr : ContinuousOn r (Icc 0 Real.pi) := cα'.sub (continuousOn_const.mul hw)
  have j1 : IntervalIntegrable (fun z => α' z * starRingEnd ℂ (β z) + α z * starRingEnd ℂ (β' z)) volume 0 Real.pi :=
    iiC ((cα'.mul (hstar.comp_continuousOn cβ)).add (cα.mul (hstar.comp_continuousOn cβ')))
  have j2 : ContinuousOn (fun z => r z * starRingEnd ℂ (β z) + β z * starRingEnd ℂ (r z)) (Icc 0 Real.pi) :=
    (cr.mul (hstar.comp_continuousOn cβ)).add (cβ.mul (hstar.comp_continuousOn cr))
  -- the integral of the products
  have h1 : ∫ z in (0 : ℝ)..Real.pi, (α' z * starRingEnd ℂ (β z) + α z * starRingEnd ℂ (β' z)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ.le (f := fun z => α z * starRingEnd ℂ (β z))
      (cα.mul (hstar.comp_continuousOn cβ)) (fun z hz => ?_) j1]
    · simp [hα, u0, v0, uπ, vπ]
    · have d1 := (dα z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      have d2 := (dβ z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      exact d1.mul d2.star
  have h2 : (K : ℂ) * ∫ z in (0 : ℝ)..Real.pi, (u z * starRingEnd ℂ (Complex.I * k₂ * w z - v' z)
        + v z * starRingEnd ℂ (u' z - Complex.I * k₁ * w z)
        + w z * starRingEnd ℂ (Complex.I * k₁ * v z - Complex.I * k₂ * u z))
      = ∫ z in (0 : ℝ)..Real.pi, (r z * starRingEnd ℂ (β z) + β z * starRingEnd ℂ (r z)) := by
    rw [← sub_zero (∫ z in (0 : ℝ)..Real.pi, (r z * starRingEnd ℂ (β z) + β z * starRingEnd ℂ (r z))),
      ← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (iiC j2) j1]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hr, hα, hα', hβ, hβ', hKC, map_add, map_sub, map_mul, map_neg, map_pow, Complex.conj_I, map_intCast]
    ring
  -- the integral of the squares
  have h3 : K * ∫ z in (0 : ℝ)..Real.pi, (‖Complex.I * k₂ * w z - v' z‖ ^ 2 + ‖u' z - Complex.I * k₁ * w z‖ ^ 2
        + ‖Complex.I * k₁ * v z - Complex.I * k₂ * u z‖ ^ 2)
      = ∫ z in (0 : ℝ)..Real.pi, (‖β' z‖ ^ 2 + (‖r z‖ ^ 2 + K * ‖β z‖ ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hr, hα', hβ, hβ', hK, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have i1 : IntervalIntegrable (fun z => ‖β z‖ ^ 2) volume 0 Real.pi := ii (cβ.norm.pow 2)
  have i2 : IntervalIntegrable (fun z => ‖r z‖ ^ 2) volume 0 Real.pi := ii (cr.norm.pow 2)
  have i3 : IntervalIntegrable (fun z => ‖β' z‖ ^ 2) volume 0 Real.pi := ii (cβ'.norm.pow 2)
  have h4 := wirtinger_zero_ends dβ cβ' (by simp [hβ, u0, v0]) (by simp [hβ, uπ, vπ])
  have h5 : √2 * ‖∫ z in (0 : ℝ)..Real.pi, (r z * starRingEnd ℂ (β z) + β z * starRingEnd ℂ (r z))‖ ≤
      ∫ z in (0 : ℝ)..Real.pi, (2 * ‖β z‖ ^ 2 + ‖r z‖ ^ 2) := by
    have h6 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun z => r z * starRingEnd ℂ (β z) + β z * starRingEnd ℂ (r z)) hπ.le
    refine (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg 2)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hπ.le
      (ii (continuousOn_const.mul j2.norm))
      ((i1.const_mul 2).add i2) fun z _ => two_sq_add_sq _ _
  rw [intervalIntegral.integral_add i3 (i2.add (i1.const_mul K)), intervalIntegral.integral_add i2 (i1.const_mul K),
    intervalIntegral.integral_const_mul] at h3
  rw [← h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
    intervalIntegral.integral_add (i1.const_mul 2) i2, intervalIntegral.integral_const_mul] at h5
  have h7 : 0 ≤ ∫ z in (0 : ℝ)..Real.pi, ‖β z‖ ^ 2 := intervalIntegral.integral_nonneg hπ.le fun z _ => by positivity
  refine le_of_mul_le_mul_left ?_ (show 0 < K by linarith)
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right hK1 h7]

namespace CurlInequality

/-! ## Fourier coefficients in the two directions of length `2π` -/

/-- The plane wave with the wave vector `-k`. -/
@[expose] noncomputable def wave (k : Fin 2 → ℤ) (x y : ℝ) : ℂ := Complex.exp (-(Complex.I * (k 0 * x + k 1 * y)))

/-- The Fourier coefficient on the rectangle `[0, 2π] × [-π, π]`, not normalized. -/
@[expose] noncomputable def coef (k : Fin 2 → ℤ) (h : ℝ → ℝ → ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, wave k x y * (h x y : ℂ)

/-- The point with the coordinates `x`, `y`, `z`. -/
@[expose] noncomputable def point (x y z : ℝ) : Space := !₂[x, y, z]

/-- The derivative in the direction of a coordinate. -/
@[expose] noncomputable def partialAt (i : Fin 3) (f : Space → ℝ) (p : Space) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

/-! ### Continuity and sums -/

theorem continuous_wave (k : Fin 2 → ℤ) : Continuous (Function.uncurry (wave k)) := by
  unfold wave Function.uncurry
  fun_prop

theorem continuous_wave_mul {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (k : Fin 2 → ℤ) :
    Continuous (Function.uncurry fun x y => wave k x y * (h x y : ℂ)) :=
  (continuous_wave k).mul (Complex.continuous_ofReal.comp hh)

theorem continuous_inner_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ℝ → ℝ → E}
    (hH : Continuous (Function.uncurry H)) (a b : ℝ) : Continuous fun x => ∫ y in a..b, H x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH a b

theorem integral_integral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₁ H₂ : ℝ → ℝ → E}
    (h₁ : Continuous (Function.uncurry H₁)) (h₂ : Continuous (Function.uncurry H₂)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, (H₁ x y + H₂ x y) = (∫ x in a..b, ∫ y in c..d, H₁ x y) + ∫ x in a..b, ∫ y in c..d, H₂ x y := by
  rw [← intervalIntegral.integral_add ((continuous_inner_integral h₁ c d).intervalIntegrable _ _)
    ((continuous_inner_integral h₂ c d).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral.integral_add ((h₁.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
    ((h₂.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)

theorem coef_add {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (k : Fin 2 → ℤ) : coef k (fun x y => f x y + g x y) = coef k f + coef k g := by
  rw [coef, coef, coef, ← integral_integral_add (continuous_wave_mul hf k) (continuous_wave_mul hg k)]
  simp only [Complex.ofReal_add, mul_add]

/-! ### Parseval's identity -/

/-- The measure of total mass one on the circle `ℝ / ℤ`. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The lower corner of the unit square that is scaled to the rectangle. -/
noncomputable def corner : Fin 2 → ℝ := ![0, -(1 / 2)]

/-- The unit square. -/
def square : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}

theorem measurableSet_square : MeasurableSet square :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

theorem integral_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : ℝ → ℝ → E}
    (hH : Continuous (Function.uncurry H)) :
    ∫ x in square, H (2 * Real.pi * x 0) (2 * Real.pi * x 1)
      = (1 / (4 * Real.pi ^ 2)) • ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, H x y := by
  have hπ := Real.pi_pos
  have h1 : square = MeasurableEquiv.finTwoArrow ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ Ioc (-(1 / 2) : ℝ) (1 / 2)) := by
    ext x
    simp only [square, corner, mem_ofPred_eq, Fin.forall_fin_two, mem_preimage, mem_prod]
    norm_num [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
  have h2 : Continuous fun p : ℝ × ℝ => H (2 * Real.pi * p.1) (2 * Real.pi * p.2) :=
    hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * Real.pi * p.1, 2 * Real.pi * p.2))
  have h3 := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ => H (2 * Real.pi * p.1) (2 * Real.pi * p.2)) (Ioc (0 : ℝ) 1 ×ˢ Ioc (-(1 / 2) : ℝ) (1 / 2))
  rw [h1]
  refine Eq.trans h3 ?_
  rw [Measure.volume_eq_prod, setIntegral_prod _ ((h2.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)),
    ← intervalIntegral.integral_of_le zero_le_one]
  have h4 : ∀ x : ℝ, ∫ y in Ioc (-(1 / 2) : ℝ) (1 / 2), H (2 * Real.pi * x) (2 * Real.pi * y)
      = (2 * Real.pi)⁻¹ • ∫ y in (-Real.pi)..Real.pi, H (2 * Real.pi * x) y := by
    intro x
    rw [← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_left (fun y => H (2 * Real.pi * x) y) (by positivity)]
    congr 2 <;> ring
  simp only [h4]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left (fun x => ∫ y in (-Real.pi)..Real.pi, H x y) (by positivity), smul_smul,
    mul_zero, mul_one]
  congr 1
  field_simp
  norm_num

/-- The function on the torus that belongs to a function on the rectangle. -/
noncomputable def onTorus (h : ℝ → ℝ → ℝ) (θ : UnitAddTorus (Fin 2)) : ℂ :=
  h (2 * Real.pi * (UnitAddTorus.measurableEquivPiIoc corner θ).1 0)
    (2 * Real.pi * (UnitAddTorus.measurableEquivPiIoc corner θ).1 1)

theorem onTorus_coe (h : ℝ → ℝ → ℝ) {x : Fin 2 → ℝ} (hx : x ∈ square) :
    onTorus h (fun i => (x i : UnitAddCircle)) = h (2 * Real.pi * x 0) (2 * Real.pi * x 1) := by
  have h1 : (fun i => (x i : UnitAddCircle)) = (UnitAddTorus.measurableEquivPiIoc corner).symm ⟨x, hx⟩ := rfl
  rw [onTorus, h1, MeasurableEquiv.apply_symm_apply]

theorem memLp_onTorus {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) :
    MemLp (onTorus h) 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn hh.continuousOn
  have m1 : Measurable fun θ : UnitAddTorus (Fin 2) => (UnitAddTorus.measurableEquivPiIoc corner θ).1 :=
    measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc corner).measurable
  have m2 : Measurable (onTorus h) :=
    Complex.measurable_ofReal.comp (hh.measurable.comp
      ((((measurable_pi_apply 0).comp m1).const_mul _).prodMk (((measurable_pi_apply 1).comp m1).const_mul _)))
  refine MemLp.of_bound m2.aestronglyMeasurable C (Filter.Eventually.of_forall fun θ => ?_)
  have h0 := (UnitAddTorus.measurableEquivPiIoc corner θ).2 0
  have h1 := (UnitAddTorus.measurableEquivPiIoc corner θ).2 1
  have e0 : corner 0 = 0 := rfl
  have e1 : corner 1 = -(1 / 2) := rfl
  rw [e0, mem_Ioc] at h0
  rw [e1, mem_Ioc] at h1
  have h2 := hC (2 * Real.pi * (UnitAddTorus.measurableEquivPiIoc corner θ).1 0,
    2 * Real.pi * (UnitAddTorus.measurableEquivPiIoc corner θ).1 1) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [onTorus, Complex.norm_real, Function.uncurry] using h2
  · exact mul_nonneg (by positivity) h0.1.le
  · nlinarith [h0.2]
  · nlinarith [h1.1]
  · nlinarith [h1.2]

theorem mFourierCoeff_onTorus {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (onTorus h) k = (1 / (4 * Real.pi ^ 2) : ℝ) • coef k h := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ corner, coef,
    ← integral_square (H := fun x y => wave k x y * (h x y : ℂ))
      ((continuous_wave k).mul (Complex.continuous_ofReal.comp hh))]
  refine setIntegral_congr_fun measurableSet_square fun x hx => ?_
  rw [onTorus_coe h hx, smul_eq_mul]
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply, fourier_coe_apply, wave]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Parseval's identity on the rectangle. -/
theorem hasSum_sq_coef {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) :
    HasSum (fun k => ‖coef k h‖ ^ 2)
      (4 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, h x y ^ 2) := by
  have hπ := Real.pi_pos
  have h1 := UnitAddTorus.hasSum_sq_mFourierCoeff ((memLp_onTorus hh).toLp (onTorus h))
  have h2 := (memLp_onTorus hh).coeFn_toLp
  have h3 : ∀ k, UnitAddTorus.mFourierCoeff ((memLp_onTorus hh).toLp (onTorus h)) k
      = (1 / (4 * Real.pi ^ 2) : ℝ) • coef k h := by
    intro k
    rw [← mFourierCoeff_onTorus hh]
    refine integral_congr_ae ?_
    filter_upwards [h2] with θ hθ
    rw [hθ]
  have h4 : ∫ θ, ‖((memLp_onTorus hh).toLp (onTorus h)) θ‖ ^ 2
      = (1 / (4 * Real.pi ^ 2) : ℝ) • ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, h x y ^ 2 := by
    have c1 : Continuous (Function.uncurry fun x y => h x y ^ 2) := hh.pow 2
    rw [← integral_square c1]
    have h5 : ∫ θ, ‖((memLp_onTorus hh).toLp (onTorus h)) θ‖ ^ 2 = ∫ θ, ‖onTorus h θ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h2] with θ hθ
      rw [hθ]
    rw [h5, UnitAddTorus.integral_preimage _ corner]
    refine setIntegral_congr_fun measurableSet_square fun x hx => ?_
    rw [onTorus_coe h hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h4] at h1
  simp only [h3, norm_smul, mul_pow] at h1
  have h6 := h1.mul_left ((4 * Real.pi ^ 2) ^ 2)
  convert h6 using 1
  · funext k
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
  · rw [smul_eq_mul]
    field_simp

/-- Parseval's identity for a product. -/
theorem hasSum_mul_coef {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    HasSum (fun k => (coef k f * starRingEnd ℂ (coef k g)).re)
      (4 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, f x y * g x y) := by
  have hfg : Continuous (Function.uncurry fun x y => f x y + g x y) := hf.add hg
  have h1 := (((hasSum_sq_coef hfg).sub (hasSum_sq_coef hf)).sub (hasSum_sq_coef hg)).mul_left (1 / 2)
  have h2 : ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, (f x y + g x y) ^ 2
      = ((∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, f x y ^ 2)
        + ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, g x y ^ 2)
        + ((∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, f x y * g x y)
        + ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, f x y * g x y) := by
    have c1 : Continuous (Function.uncurry fun x y => f x y ^ 2) := hf.pow 2
    have c2 : Continuous (Function.uncurry fun x y => g x y ^ 2) := hg.pow 2
    have c3 : Continuous (Function.uncurry fun x y => f x y * g x y) := hf.mul hg
    have c4 : Continuous (Function.uncurry fun x y => f x y ^ 2 + g x y ^ 2) := c1.add c2
    have c5 : Continuous (Function.uncurry fun x y => f x y * g x y + f x y * g x y) := c3.add c3
    rw [← integral_integral_add c1 c2, ← integral_integral_add c3 c3, ← integral_integral_add c4 c5]
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
    ring
  convert h1 using 1
  · funext k
    rw [coef_add hf hg, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · rw [h2]
    ring

/-! ### Derivatives of the coefficients -/

theorem point_eq (x y z : ℝ) : point x y z = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1
    + z • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [point]

theorem hasDerivAt_point_zero (x y z : ℝ) : HasDerivAt (fun x => point x y z) (EuclideanSpace.single 0 1) x := by
  simp only [point_eq]
  simpa using (((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
    (y • EuclideanSpace.single 1 1)).add_const (z • EuclideanSpace.single 2 1)

theorem hasDerivAt_point_one (x y z : ℝ) : HasDerivAt (fun y => point x y z) (EuclideanSpace.single 1 1) y := by
  simp only [point_eq]
  simpa using (((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add
    (x • EuclideanSpace.single 0 1)).add_const (z • EuclideanSpace.single 2 1)

theorem hasDerivAt_point_two (x y z : ℝ) : HasDerivAt (fun z => point x y z) (EuclideanSpace.single 2 1) z := by
  simp only [point_eq]
  simpa using ((hasDerivAt_id z).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
    (x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1)

theorem hasDerivAt_wave_zero (k : Fin 2 → ℤ) (x y : ℝ) :
    HasDerivAt (fun x => wave k x y) (-(Complex.I * k 0) * wave k x y) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(Complex.I * (k 0 * (x : ℂ) + k 1 * y))) (-(Complex.I * k 0)) x :=
    ((((hasDerivAt_id x).ofReal_comp.const_mul (k 0 : ℂ)).add_const ((k 1 : ℂ) * y)).const_mul Complex.I).neg.congr_deriv
      (by simp)
  rw [mul_comm]
  exact h1.cexp

theorem hasDerivAt_wave_one (k : Fin 2 → ℤ) (x y : ℝ) :
    HasDerivAt (fun y => wave k x y) (-(Complex.I * k 1) * wave k x y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(Complex.I * (k 0 * (x : ℂ) + k 1 * y))) (-(Complex.I * k 1)) y :=
    ((((hasDerivAt_id y).ofReal_comp.const_mul (k 1 : ℂ)).const_add ((k 0 : ℂ) * x)).const_mul Complex.I).neg.congr_deriv
      (by simp)
  rw [mul_comm]
  exact h1.cexp

/-- The derivative of an integral with a parameter. -/
theorem hasDerivAt_integral_param {F G : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (h : ∀ s t, HasDerivAt (fun s => F s t) (G s t) s) (a b s : ℝ) :
    HasDerivAt (fun s => ∫ t in a..b, F s t) (∫ t in a..b, G s t) s := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    hG.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun x => (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hF.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)
    (hG.comp (Continuous.prodMk_right s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht x hx => hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t _ x _ => h x t)).2

theorem continuous_partialAt {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : Continuous (partialAt i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_double_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ℝ → ℝ → ℝ → E}
    (hH : Continuous fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 q.2) (a b c d : ℝ) :
    Continuous fun z => ∫ x in a..b, ∫ y in c..d, H z x y := by
  have h1 : Continuous fun q : ℝ × ℝ => ∫ y in c..d, H q.1 q.2 y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (q : ℝ × ℝ) y => H q.1 q.2 y) hH c d
  exact continuous_inner_integral (H := fun z x => ∫ y in c..d, H z x y) h1 a b

/-- The function of `x` and `y` at the height `z`. -/
noncomputable def slice (f : Space → ℝ) (z x y : ℝ) : ℝ := f (point x y z)

theorem hasDerivAt_slice_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x y z : ℝ) :
    HasDerivAt (fun x => (slice f z x y : ℂ)) (slice (partialAt 0 f) z x y : ℂ) x :=
  ((hf.differentiable (by simp) (point x y z)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_point_zero x y z)).ofReal_comp

theorem hasDerivAt_slice_one {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x y z : ℝ) :
    HasDerivAt (fun y => (slice f z x y : ℂ)) (slice (partialAt 1 f) z x y : ℂ) y :=
  ((hf.differentiable (by simp) (point x y z)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_point_one x y z)).ofReal_comp

theorem hasDerivAt_slice_two {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x y z : ℝ) :
    HasDerivAt (fun z => (slice f z x y : ℂ)) (slice (partialAt 2 f) z x y : ℂ) z :=
  ((hf.differentiable (by simp) (point x y z)).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_point_two x y z)).ofReal_comp

theorem continuous_slice {f : Space → ℝ} (hf : Continuous f) :
    Continuous fun q : (ℝ × ℝ) × ℝ => slice f q.1.1 q.1.2 q.2 := by
  unfold slice point
  fun_prop

theorem continuous_slice_at {f : Space → ℝ} (hf : Continuous f) (z : ℝ) : Continuous (Function.uncurry (slice f z)) :=
  (continuous_slice hf).comp (by fun_prop : Continuous fun q : ℝ × ℝ => ((z, q.1), q.2))

theorem continuous_wave_mul_slice {f : Space → ℝ} (hf : Continuous f) (k : Fin 2 → ℤ) :
    Continuous fun q : (ℝ × ℝ) × ℝ => wave k q.1.2 q.2 * (slice f q.1.1 q.1.2 q.2 : ℂ) :=
  ((continuous_wave k).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2))).mul
    (Complex.continuous_ofReal.comp (continuous_slice hf))

theorem continuous_wave_mul_slice_line {f : Space → ℝ} (hf : Continuous f) (k : Fin 2 → ℤ) (x : ℝ) :
    Continuous (Function.uncurry fun z y => wave k x y * (slice f z x y : ℂ)) := by
  have h1 : Continuous fun q : ℝ × ℝ => wave k x q.2 := by
    unfold wave
    fun_prop
  have h2 : Continuous fun q : ℝ × ℝ => slice f q.1 x q.2 := by
    unfold slice point
    fun_prop
  exact h1.mul (Complex.continuous_ofReal.comp h2)

theorem continuous_coef {f : Space → ℝ} (hf : Continuous f) (k : Fin 2 → ℤ) : Continuous fun z => coef k (slice f z) :=
  continuous_double_integral (H := fun z x y => wave k x y * (slice f z x y : ℂ)) (continuous_wave_mul_slice hf k) _ _ _ _

/-- The derivative of a coefficient with respect to the height. -/
theorem hasDerivAt_coef {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 2 → ℤ) (z : ℝ) :
    HasDerivAt (fun z => coef k (slice f z)) (coef k (slice (partialAt 2 f) z)) z := by
  have h0 := continuous_wave_mul_slice hf.continuous k
  have h1 := continuous_wave_mul_slice (continuous_partialAt hf 2) k
  have h2 : ∀ x s : ℝ, HasDerivAt (fun z => ∫ y in (-Real.pi)..Real.pi, wave k x y * (slice f z x y : ℂ))
      (∫ y in (-Real.pi)..Real.pi, wave k x y * (slice (partialAt 2 f) s x y : ℂ)) s := fun x s =>
    hasDerivAt_integral_param (F := fun z y => wave k x y * (slice f z x y : ℂ))
      (G := fun z y => wave k x y * (slice (partialAt 2 f) z x y : ℂ))
      (continuous_wave_mul_slice_line hf.continuous k x) (continuous_wave_mul_slice_line (continuous_partialAt hf 2) k x)
      (fun r y => (hasDerivAt_slice_two hf x y r).const_mul (wave k x y)) _ _ s
  have h3 : Continuous (Function.uncurry fun z x => ∫ y in (-Real.pi)..Real.pi, wave k x y * (slice f z x y : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => wave k q.2 y * (slice f q.1 q.2 y : ℂ)) h0 _ _
  have h4 : Continuous (Function.uncurry fun z x =>
      ∫ y in (-Real.pi)..Real.pi, wave k x y * (slice (partialAt 2 f) z x y : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => wave k q.2 y * (slice (partialAt 2 f) q.1 q.2 y : ℂ)) h1 _ _
  simp only [coef]
  exact hasDerivAt_integral_param h3 h4 (fun s x => h2 x s) _ _ z

theorem coef_mul_add (k : Fin 2 → ℤ) (c : ℂ) {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) :
    ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, (c * wave k x y * (f x y : ℂ) + wave k x y * (g x y : ℂ))
      = c * coef k f + coef k g := by
  have h1 : Continuous (Function.uncurry fun x y => c * wave k x y * (f x y : ℂ)) :=
    (continuous_const.mul (continuous_wave k)).mul (Complex.continuous_ofReal.comp hf)
  rw [integral_integral_add h1 (continuous_wave_mul hg k), coef, coef]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- Integration by parts in the first direction. -/
theorem coef_partial_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 2 → ℤ) {z : ℝ}
    (h0 : ∀ y ∈ Icc (-Real.pi) Real.pi, f (point 0 y z) = 0)
    (h1 : ∀ y ∈ Icc (-Real.pi) Real.pi, f (point (2 * Real.pi) y z) = 0) :
    coef k (slice (partialAt 0 f) z) = Complex.I * k 0 * coef k (slice f z) := by
  have hπ := Real.pi_pos
  have c0 := continuous_slice_at hf.continuous z
  have c1 := continuous_slice_at (continuous_partialAt hf 0) z
  have c2 : Continuous (Function.uncurry fun x y => -(Complex.I * k 0) * wave k x y * (slice f z x y : ℂ)
      + wave k x y * (slice (partialAt 0 f) z x y : ℂ)) :=
    ((continuous_const.mul (continuous_wave k)).mul (Complex.continuous_ofReal.comp c0)).add
      (continuous_wave_mul c1 k)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun x _ => hasDerivAt_integral_param (continuous_wave_mul c0 k) c2 (fun s t =>
      (hasDerivAt_wave_zero k s t).mul (hasDerivAt_slice_zero hf s t z)) (-Real.pi) Real.pi x)
    ((continuous_inner_integral c2 _ _).intervalIntegrable _ _)
  have h3 : ∀ x, (∀ y ∈ Icc (-Real.pi) Real.pi, f (point x y z) = 0) →
      ∫ y in (-Real.pi)..Real.pi, wave k x y * (slice f z x y : ℂ) = 0 := by
    intro x hx
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    simp only [slice, hx y hy, Complex.ofReal_zero, mul_zero]
  rw [coef_mul_add k _ c0 c1, h3 _ h0, h3 _ h1, sub_zero] at h2
  linear_combination h2

/-- Integration by parts in the second direction. -/
theorem coef_partial_one {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 2 → ℤ) {z : ℝ}
    (h0 : ∀ x ∈ Icc 0 (2 * Real.pi), f (point x (-Real.pi) z) = 0)
    (h1 : ∀ x ∈ Icc 0 (2 * Real.pi), f (point x Real.pi z) = 0) :
    coef k (slice (partialAt 1 f) z) = Complex.I * k 1 * coef k (slice f z) := by
  have hπ := Real.pi_pos
  have c0 := continuous_slice_at hf.continuous z
  have c1 := continuous_slice_at (continuous_partialAt hf 1) z
  have c2 : Continuous (Function.uncurry fun x y => -(Complex.I * k 1) * wave k x y * (slice f z x y : ℂ)
      + wave k x y * (slice (partialAt 1 f) z x y : ℂ)) :=
    ((continuous_const.mul (continuous_wave k)).mul (Complex.continuous_ofReal.comp c0)).add
      (continuous_wave_mul c1 k)
  have h2 : ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, (-(Complex.I * k 1) * wave k x y * (slice f z x y : ℂ)
      + wave k x y * (slice (partialAt 1 f) z x y : ℂ)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    beta_reduce
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hasDerivAt_wave_one k x y).mul (hasDerivAt_slice_one hf x y z))
      ((c2.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)]
    simp [slice, h0 x hx, h1 x hx]
  rw [coef_mul_add k _ c0 c1] at h2
  linear_combination h2

theorem coef_sub {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (k : Fin 2 → ℤ) : coef k (fun x y => f x y - g x y) = coef k f - coef k g := by
  have h1 := coef_add (f := fun x y => f x y - g x y) (hf.sub hg) hg k
  simp only [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

/-- The coefficient for `k = 0` is real. -/
theorem coef_zero_im (h : ℝ → ℝ → ℝ) : (coef 0 h).im = 0 := by
  have h1 : coef 0 h = ((∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, h x y : ℝ) : ℂ) := by
    rw [coef, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [wave]
  rw [h1, Complex.ofReal_im]

/-! ### Integrals over the box -/

/-- The coordinates of space, with the third one first. -/
noncomputable def coordinates : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

theorem coordinates_apply (p : Space) : coordinates p = (p 2, p 0, p 1) := by rfl

theorem measurePreserving_coordinates : MeasurePreserving coordinates := by
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans ?_
  exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)

theorem point_coordinates (p : Space) : point (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

theorem continuous_point : Continuous fun q : ℝ × (ℝ × ℝ) => point q.2.1 q.2.2 q.1 := by
  unfold point
  fun_prop

theorem boxSet_eq : boxSet = (fun q : ℝ × (ℝ × ℝ) => point q.2.1 q.2.2 q.1) ''
    (Icc 0 Real.pi ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi)) := by
  ext p
  constructor
  · exact fun hp => ⟨(p 2, p 0, p 1), ⟨hp.2.2, hp.1, hp.2.1⟩, point_coordinates p⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.2.1, hq.2.2, hq.1⟩

theorem isCompact_boxSet : IsCompact boxSet := by
  rw [boxSet_eq]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_point

/-- Fubini's theorem on the box. -/
theorem integral_boxSet {h : Space → ℝ} (hh : Continuous h) :
    ∫ p in boxSet, h p = ∫ z in (0 : ℝ)..Real.pi, ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi,
      h (point x y z) := by
  have hπ := Real.pi_pos
  have h1 : boxSet = coordinates ⁻¹' (Icc 0 Real.pi ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi)) := by
    ext p
    simp only [boxSet, mem_ofPred_eq, mem_preimage, coordinates_apply, mem_prod, mem_Icc]
    tauto
  have h2 : Continuous fun q : ℝ × (ℝ × ℝ) => h (point q.2.1 q.2.2 q.1) := hh.comp continuous_point
  have h3 := measurePreserving_coordinates.setIntegral_preimage_emb coordinates.measurableEmbedding
    (fun q : ℝ × (ℝ × ℝ) => h (point q.2.1 q.2.2 q.1)) (Icc 0 Real.pi ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi))
  simp only [coordinates_apply, point_coordinates] at h3
  rw [h1, h3, Measure.volume_eq_prod, setIntegral_prod _
    (h2.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hπ.le]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have h4 : Continuous fun q : ℝ × ℝ => h (point q.1 q.2 z) := h2.comp (Continuous.prodMk_right z)
  simp only
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (h4.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- The estimate of the sum from the estimates of the terms. -/
theorem abs_integral_le_of_hasSum {R N P : (Fin 2 → ℤ) → ℝ → ℝ} {ρ ν p : ℝ → ℝ} (cR : ∀ k, Continuous (R k))
    (cP : ∀ k, Continuous (P k)) (cρ : Continuous ρ) (cν : Continuous ν)
    (hR : ∀ z, HasSum (fun k => R k z) (ρ z)) (hN : ∀ z, HasSum (fun k => N k z) (ν z))
    (hP : ∀ z, HasSum (fun k => P k z) (p z)) (hR0 : ∀ k z, 0 ≤ R k z) (hPNR : ∀ k z, |P k z| ≤ N k z + R k z)
    (h : ∀ k, √2 * |∫ z in (0 : ℝ)..Real.pi, P k z| ≤ ∫ z in (0 : ℝ)..Real.pi, R k z) :
    √2 * |∫ z in (0 : ℝ)..Real.pi, p z| ≤ ∫ z in (0 : ℝ)..Real.pi, ρ z := by
  have h1 : HasSum (fun k => ∫ z in (0 : ℝ)..Real.pi, R k z) (∫ z in (0 : ℝ)..Real.pi, ρ z) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence R (fun k => (cR k).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun z _ => (Real.norm_of_nonneg (hR0 k z)).le)
      (Filter.Eventually.of_forall fun z _ => (hR z).summable) ?_ (Filter.Eventually.of_forall fun z _ => hR z)
    simp only [(hR _).tsum_eq]
    exact cρ.intervalIntegrable _ _
  have h2 : HasSum (fun k => ∫ z in (0 : ℝ)..Real.pi, P k z) (∫ z in (0 : ℝ)..Real.pi, p z) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k z => N k z + R k z)
      (fun k => (cP k).aestronglyMeasurable) (fun k => Filter.Eventually.of_forall fun z _ => hPNR k z)
      (Filter.Eventually.of_forall fun z _ => ((hN z).add (hR z)).summable) ?_
      (Filter.Eventually.of_forall fun z _ => hP z)
    simp only [((hN _).add (hR _)).tsum_eq]
    exact (cν.add cρ).intervalIntegrable _ _
  have h3 := (h2.mul_left √2).norm_le_of_bounded h1 fun k => ?_
  · rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h3
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact h k

/-! ### Vector fields -/

/-- The coefficient of a component of a vector field at the height `z`. -/
noncomputable def fieldCoef (F : Space → Space) (k : Fin 2 → ℤ) (j : Fin 3) (z : ℝ) : ℂ :=
  coef k (slice (fun p => F p j) z)

/-- The real part of the product of the coefficients of two vector fields. -/
noncomputable def pairing (F G : Space → Space) (k : Fin 2 → ℤ) (z : ℝ) : ℝ :=
  ∑ j : Fin 3, (fieldCoef F k j z * starRingEnd ℂ (fieldCoef G k j z)).re

theorem continuous_component {F : Space → Space} (hF : Continuous F) (j : Fin 3) : Continuous fun p => F p j :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp hF

theorem continuous_fieldCoef {F : Space → Space} (hF : Continuous F) (k : Fin 2 → ℤ) (j : Fin 3) :
    Continuous (fieldCoef F k j) :=
  continuous_coef (continuous_component hF j) k

theorem continuous_pairing {F G : Space → Space} (hF : Continuous F) (hG : Continuous G) (k : Fin 2 → ℤ) :
    Continuous (pairing F G k) := by
  unfold pairing
  exact continuous_finsetSum _ fun j _ => Complex.continuous_re.comp
    ((continuous_fieldCoef hF k j).mul (Complex.continuous_conj.comp (continuous_fieldCoef hG k j)))

theorem pairing_self (F : Space → Space) (k : Fin 2 → ℤ) (z : ℝ) :
    pairing F F k z = ‖fieldCoef F k 0 z‖ ^ 2 + ‖fieldCoef F k 1 z‖ ^ 2 + ‖fieldCoef F k 2 z‖ ^ 2 := by
  simp only [pairing, Fin.sum_univ_three, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem abs_pairing_le (F G : Space → Space) (k : Fin 2 → ℤ) (z : ℝ) :
    |pairing F G k z| ≤ pairing F F k z + pairing G G k z := by
  have h1 : ∀ c d : ℂ, |(c * starRingEnd ℂ d).re| ≤ ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    intro c d
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖c‖ - ‖d‖), sq_nonneg ‖c‖, sq_nonneg ‖d‖]
  rw [pairing_self, pairing_self, pairing, Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  linarith [h1 (fieldCoef F k 0 z) (fieldCoef G k 0 z), h1 (fieldCoef F k 1 z) (fieldCoef G k 1 z),
    h1 (fieldCoef F k 2 z) (fieldCoef G k 2 z)]

/-- Parseval's identity for vector fields. -/
theorem hasSum_pairing {F G : Space → Space} (hF : Continuous F) (hG : Continuous G) (z : ℝ) :
    HasSum (fun k => pairing F G k z) (4 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi,
      inner ℝ (F (point x y z)) (G (point x y z))) := by
  have c1 := fun j => continuous_slice_at (continuous_component hF j) z
  have c2 := fun j => continuous_slice_at (continuous_component hG j) z
  have c3 : ∀ j, Continuous (Function.uncurry fun x y => slice (fun p => F p j) z x y * slice (fun p => G p j) z x y) :=
    fun j => (c1 j).mul (c2 j)
  have c4 : Continuous (Function.uncurry fun x y => slice (fun p => F p 0) z x y * slice (fun p => G p 0) z x y
      + slice (fun p => F p 1) z x y * slice (fun p => G p 1) z x y) := (c3 0).add (c3 1)
  have h1 := hasSum_sum (s := Finset.univ) fun (j : Fin 3) _ => hasSum_mul_coef (c1 j) (c2 j)
  rw [Fin.sum_univ_three, ← mul_add, ← mul_add, ← integral_integral_add (c3 0) (c3 1),
    ← integral_integral_add c4 (c3 2)] at h1
  have h2 : ∀ x y : ℝ, inner ℝ (F (point x y z)) (G (point x y z))
      = slice (fun p => F p 0) z x y * slice (fun p => G p 0) z x y
        + slice (fun p => F p 1) z x y * slice (fun p => G p 1) z x y
        + slice (fun p => F p 2) z x y * slice (fun p => G p 2) z x y := by
    intro x y
    simp only [slice, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  simp only [h2]
  exact h1

/-! ### The curl -/

theorem partialAt_component {b : Space → Space} (hb : ContDiff ℝ ∞ b) (i j : Fin 3) (p : Space) :
    partialAt i (fun q => b q j) p = fderiv ℝ b p (EuclideanSpace.single i 1) j := by
  have h1 := ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt (x := b p)).comp p
    (hb.differentiable (by simp) p).hasFDerivAt
  have h2 : (fun q => b q j) = (EuclideanSpace.proj j : Space →L[ℝ] ℝ) ∘ b := rfl
  rw [partialAt, h2, h1.fderiv]
  rfl

theorem contDiff_component {b : Space → Space} (hb : ContDiff ℝ ∞ b) (j : Fin 3) : ContDiff ℝ ∞ fun p => b p j :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hb

theorem curl_zero {b : Space → Space} (hb : ContDiff ℝ ∞ b) (p : Space) :
    curl b p 0 = partialAt 1 (fun q => b q 2) p - partialAt 2 (fun q => b q 1) p := by
  rw [partialAt_component hb, partialAt_component hb]
  rfl

theorem curl_one {b : Space → Space} (hb : ContDiff ℝ ∞ b) (p : Space) :
    curl b p 1 = partialAt 2 (fun q => b q 0) p - partialAt 0 (fun q => b q 2) p := by
  rw [partialAt_component hb, partialAt_component hb]
  rfl

theorem curl_two {b : Space → Space} (hb : ContDiff ℝ ∞ b) (p : Space) :
    curl b p 2 = partialAt 0 (fun q => b q 1) p - partialAt 1 (fun q => b q 0) p := by
  rw [partialAt_component hb, partialAt_component hb]
  rfl

theorem continuous_curl {b : Space → Space} (hb : ContDiff ℝ ∞ b) : Continuous (curl b) := by
  have h1 : ∀ i j : Fin 3, Continuous fun p => fderiv ℝ b p (EuclideanSpace.single i 1) j := fun i j =>
    continuous_component ((hb.continuous_fderiv (by simp)).clm_apply continuous_const) j
  unfold curl
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact (h1 1 2).sub (h1 2 1)
  · exact (h1 2 0).sub (h1 0 2)
  · exact (h1 0 1).sub (h1 1 0)

theorem coef_eq_zero (k : Fin 2 → ℤ) {h : ℝ → ℝ → ℝ}
    (hh : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ y ∈ Icc (-Real.pi) Real.pi, h x y = 0) : coef k h = 0 := by
  have hπ := Real.pi_pos
  rw [coef, intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)), intervalIntegral.integral_zero]
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  beta_reduce
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)), intervalIntegral.integral_zero]
  intro y hy
  rw [uIcc_of_le (by linarith)] at hy
  simp only [hh x hx y hy, Complex.ofReal_zero, mul_zero]

theorem point_mem_boxSet {x y z : ℝ} (hx : x ∈ Icc 0 (2 * Real.pi)) (hy : y ∈ Icc (-Real.pi) Real.pi)
    (hz : z ∈ Icc 0 Real.pi) : point x y z ∈ boxSet := ⟨hx, hy, hz⟩

section Mode

variable {b : Space → Space} (hb : ContDiff ℝ ∞ b)
  (hx : ∀ p ∈ boxSet, p 0 = 0 ∨ p 0 = 2 * Real.pi → b p 1 = 0 ∧ b p 2 = 0)
  (hy : ∀ p ∈ boxSet, p 1 = -Real.pi ∨ p 1 = Real.pi → b p 0 = 0 ∧ b p 2 = 0)
  (hz : ∀ p ∈ boxSet, p 2 = 0 ∨ p 2 = Real.pi → b p 0 = 0 ∧ b p 1 = 0)

include hb

theorem hasDerivAt_fieldCoef (k : Fin 2 → ℤ) (j : Fin 3) (z : ℝ) :
    HasDerivAt (fieldCoef b k j) (coef k (slice (partialAt 2 fun p => b p j) z)) z :=
  hasDerivAt_coef (contDiff_component hb j) k z

theorem continuous_coef_partialAt (k : Fin 2 → ℤ) (j : Fin 3) :
    Continuous fun z => coef k (slice (partialAt 2 fun p => b p j) z) :=
  continuous_coef (continuous_partialAt (contDiff_component hb j) 2) k

include hy in
theorem fieldCoef_curl_zero (k : Fin 2 → ℤ) {z : ℝ} (h : z ∈ Icc 0 Real.pi) :
    fieldCoef (curl b) k 0 z
      = Complex.I * k 1 * fieldCoef b k 2 z - coef k (slice (partialAt 2 fun p => b p 1) z) := by
  have hπ := Real.pi_pos
  have h1 : slice (fun p => curl b p 0) z = fun x y => slice (partialAt 1 fun q => b q 2) z x y
      - slice (partialAt 2 fun q => b q 1) z x y := by
    funext x y
    exact curl_zero hb _
  rw [fieldCoef, h1, coef_sub (continuous_slice_at (continuous_partialAt (contDiff_component hb 2) 1) z)
    (continuous_slice_at (continuous_partialAt (contDiff_component hb 1) 2) z),
    coef_partial_one (contDiff_component hb 2) k
      (fun x hx => (hy _ (point_mem_boxSet hx ⟨le_rfl, by linarith⟩ h) (Or.inl rfl)).2)
      (fun x hx => (hy _ (point_mem_boxSet hx ⟨by linarith, le_rfl⟩ h) (Or.inr rfl)).2)]
  rfl

include hx in
theorem fieldCoef_curl_one (k : Fin 2 → ℤ) {z : ℝ} (h : z ∈ Icc 0 Real.pi) :
    fieldCoef (curl b) k 1 z
      = coef k (slice (partialAt 2 fun p => b p 0) z) - Complex.I * k 0 * fieldCoef b k 2 z := by
  have hπ := Real.pi_pos
  have h1 : slice (fun p => curl b p 1) z = fun x y => slice (partialAt 2 fun q => b q 0) z x y
      - slice (partialAt 0 fun q => b q 2) z x y := by
    funext x y
    exact curl_one hb _
  rw [fieldCoef, h1, coef_sub (continuous_slice_at (continuous_partialAt (contDiff_component hb 0) 2) z)
    (continuous_slice_at (continuous_partialAt (contDiff_component hb 2) 0) z),
    coef_partial_zero (contDiff_component hb 2) k
      (fun y hy => (hx _ (point_mem_boxSet ⟨le_rfl, by linarith⟩ hy h) (Or.inl rfl)).2)
      (fun y hy => (hx _ (point_mem_boxSet ⟨by linarith, le_rfl⟩ hy h) (Or.inr rfl)).2)]
  rfl

include hx hy in
theorem fieldCoef_curl_two (k : Fin 2 → ℤ) {z : ℝ} (h : z ∈ Icc 0 Real.pi) :
    fieldCoef (curl b) k 2 z = Complex.I * k 0 * fieldCoef b k 1 z - Complex.I * k 1 * fieldCoef b k 0 z := by
  have hπ := Real.pi_pos
  have h1 : slice (fun p => curl b p 2) z = fun x y => slice (partialAt 0 fun q => b q 1) z x y
      - slice (partialAt 1 fun q => b q 0) z x y := by
    funext x y
    exact curl_two hb _
  rw [fieldCoef, h1, coef_sub (continuous_slice_at (continuous_partialAt (contDiff_component hb 1) 0) z)
    (continuous_slice_at (continuous_partialAt (contDiff_component hb 0) 1) z),
    coef_partial_zero (contDiff_component hb 1) k
      (fun y hy => (hx _ (point_mem_boxSet ⟨le_rfl, by linarith⟩ hy h) (Or.inl rfl)).1)
      (fun y hy => (hx _ (point_mem_boxSet ⟨by linarith, le_rfl⟩ hy h) (Or.inr rfl)).1),
    coef_partial_one (contDiff_component hb 0) k
      (fun x hx => (hy _ (point_mem_boxSet hx ⟨le_rfl, by linarith⟩ h) (Or.inl rfl)).1)
      (fun x hx => (hy _ (point_mem_boxSet hx ⟨by linarith, le_rfl⟩ h) (Or.inr rfl)).1)]
  rfl

omit hb in
include hz in
theorem fieldCoef_ends (k : Fin 2 → ℤ) : (fieldCoef b k 0 0 = 0 ∧ fieldCoef b k 1 0 = 0) ∧
    fieldCoef b k 0 Real.pi = 0 ∧ fieldCoef b k 1 Real.pi = 0 := by
  have hπ := Real.pi_pos.le
  have h0 := fun x hx y hy => hz _ (point_mem_boxSet (x := x) (y := y) hx hy ⟨le_rfl, hπ⟩) (Or.inl rfl)
  have h1 := fun x hx y hy => hz _ (point_mem_boxSet (x := x) (y := y) hx hy ⟨hπ, le_rfl⟩) (Or.inr rfl)
  exact ⟨⟨coef_eq_zero k fun x hx y hy => (h0 x hx y hy).1, coef_eq_zero k fun x hx y hy => (h0 x hx y hy).2⟩,
    coef_eq_zero k fun x hx y hy => (h1 x hx y hy).1, coef_eq_zero k fun x hx y hy => (h1 x hx y hy).2⟩

include hx hy hz in
/-- The inequality for one mode. -/
theorem mode_pairing (k : Fin 2 → ℤ) : √2 * |∫ z in (0 : ℝ)..Real.pi, pairing b (curl b) k z| ≤
    ∫ z in (0 : ℝ)..Real.pi, pairing (curl b) (curl b) k z := by
  have hπ := Real.pi_pos
  have du := hasDerivAt_fieldCoef hb k 0
  have dv := hasDerivAt_fieldCoef hb k 1
  have cu := continuous_coef_partialAt hb k 0
  have cv := continuous_coef_partialAt hb k 1
  have cw := continuous_fieldCoef hb.continuous k 2
  have e0 := fun z h => fieldCoef_curl_zero hb hy k (z := z) h
  have e1 := fun z h => fieldCoef_curl_one hb hx k (z := z) h
  have e2 := fun z h => fieldCoef_curl_two hb hx hy k (z := z) h
  obtain ⟨⟨u0, v0⟩, uπ, vπ⟩ := fieldCoef_ends hz k
  by_cases hk : k = 0
  · subst hk

    have iu' : ∀ z, (coef 0 (slice (partialAt 2 fun p => b p 0) z)).im = 0 := fun z => coef_zero_im _
    have iv' : ∀ z, (coef 0 (slice (partialAt 2 fun p => b p 1) z)).im = 0 := fun z => coef_zero_im _
    have h1 := area_le_energy (f := fun z => (fieldCoef b 0 0 z).re) (g := fun z => (fieldCoef b 0 1 z).re)
      (f' := fun z => (coef 0 (slice (partialAt 2 fun p => b p 0) z)).re)
      (g' := fun z => (coef 0 (slice (partialAt 2 fun p => b p 1) z)).re)
      (fun z _ => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (du z)).hasDerivWithinAt)
      (fun z _ => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (dv z)).hasDerivWithinAt)
      (Complex.continuous_re.comp cu).continuousOn (Complex.continuous_re.comp cv).continuousOn
      (by simp [u0]) (by simp [v0]) (by simp [uπ]) (by simp [vπ])
    have h2 : ∫ z in (0 : ℝ)..Real.pi, pairing b (curl b) 0 z = ∫ z in (0 : ℝ)..Real.pi,
        ((fieldCoef b 0 1 z).re * (coef 0 (slice (partialAt 2 fun p => b p 0) z)).re
          - (fieldCoef b 0 0 z).re * (coef 0 (slice (partialAt 2 fun p => b p 1) z)).re) := by
      refine intervalIntegral.integral_congr fun z h => ?_
      rw [uIcc_of_le hπ.le] at h
      simp only [pairing, Fin.sum_univ_three, e0 z h, e1 z h, e2 z h]
      simp [iu', iv']
      ring
    have h3 : ∫ z in (0 : ℝ)..Real.pi, pairing (curl b) (curl b) 0 z = ∫ z in (0 : ℝ)..Real.pi,
        ((coef 0 (slice (partialAt 2 fun p => b p 0) z)).re ^ 2
          + (coef 0 (slice (partialAt 2 fun p => b p 1) z)).re ^ 2) := by
      refine intervalIntegral.integral_congr fun z h => ?_
      rw [uIcc_of_le hπ.le] at h
      simp only [pairing, Fin.sum_univ_three, e0 z h, e1 z h, e2 z h]
      simp [iu', iv']
      ring
    rw [h2, h3]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h1
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  · have hk' : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext fun i => by fin_cases i; exacts [h.1, h.2])
    have h1 := mode_inequality hk' (fun z _ => (du z).hasDerivWithinAt) (fun z _ => (dv z).hasDerivWithinAt)
      cu.continuousOn cv.continuousOn cw.continuousOn u0 v0 uπ vπ
    have cC : Continuous fun z => fieldCoef b k 0 z * starRingEnd ℂ (fieldCoef (curl b) k 0 z)
        + fieldCoef b k 1 z * starRingEnd ℂ (fieldCoef (curl b) k 1 z)
        + fieldCoef b k 2 z * starRingEnd ℂ (fieldCoef (curl b) k 2 z) := by
      have h2 : ∀ j, Continuous fun z => fieldCoef b k j z * starRingEnd ℂ (fieldCoef (curl b) k j z) := fun j =>
        (continuous_fieldCoef hb.continuous k j).mul
          (Complex.continuous_conj.comp (continuous_fieldCoef (continuous_curl hb) k j))
      exact ((h2 0).add (h2 1)).add (h2 2)
    have h2 := Complex.reCLM.intervalIntegral_comp_comm (cC.intervalIntegrable (μ := volume) 0 Real.pi)
    have h3 : ∫ z in (0 : ℝ)..Real.pi, pairing b (curl b) k z = (∫ z in (0 : ℝ)..Real.pi,
        (fieldCoef b k 0 z * starRingEnd ℂ (fieldCoef (curl b) k 0 z)
        + fieldCoef b k 1 z * starRingEnd ℂ (fieldCoef (curl b) k 1 z)
        + fieldCoef b k 2 z * starRingEnd ℂ (fieldCoef (curl b) k 2 z))).re := by
      rw [← Complex.reCLM_apply, ← h2]
      simp only [pairing, Fin.sum_univ_three, Complex.reCLM_apply, Complex.add_re]
    rw [h3]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq (congrArg norm
      (intervalIntegral.integral_congr fun z h => ?_))) (Real.sqrt_nonneg 2)).trans
      (h1.trans_eq (intervalIntegral.integral_congr fun z h => ?_))
    · rw [uIcc_of_le hπ.le] at h
      beta_reduce
      rw [e0 z h, e1 z h, e2 z h]
    · rw [uIcc_of_le hπ.le] at h
      beta_reduce
      rw [pairing_self, e0 z h, e1 z h, e2 z h]

include hx hy hz in
/-- The inequality for a field that is smooth on the whole space. -/
theorem curl_inequality_of_contDiff :
    √2 * |∫ p in boxSet, inner ℝ (b p) (curl b p)| ≤ ∫ p in boxSet, ‖curl b p‖ ^ 2 := by
  have hπ := Real.pi_pos
  have cb := hb.continuous
  have cc := continuous_curl hb
  have cd : ∀ {F G : Space → Space}, Continuous F → Continuous G → Continuous fun z => 4 * Real.pi ^ 2 *
      ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (-Real.pi)..Real.pi, inner ℝ (F (point x y z)) (G (point x y z)) := by
    intro F G hF hG
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => point q.1.2 q.2 q.1.1 := by
      unfold point
      fun_prop
    exact continuous_const.mul (continuous_double_integral
      (H := fun z x y => inner ℝ (F (point x y z)) (G (point x y z))) ((hF.comp h1).inner (hG.comp h1)) _ _ _ _)
  have h1 := abs_integral_le_of_hasSum (fun k => continuous_pairing cc cc k) (fun k => continuous_pairing cb cc k)
    (cd cc cc) (cd cb cb) (hasSum_pairing cc cc) (hasSum_pairing cb cb) (hasSum_pairing cb cc)
    (fun k z => by rw [pairing_self]; positivity) (fun k z => abs_pairing_le b (curl b) k z)
    (mode_pairing hb hx hy hz)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, abs_mul,
    abs_of_pos (by positivity)] at h1
  simp only [real_inner_self_eq_norm_sq] at h1
  have c1 : Continuous fun p => inner ℝ (b p) (curl b p) := cb.inner cc
  have c2 : Continuous fun p => ‖curl b p‖ ^ 2 := cc.norm.pow 2
  rw [integral_boxSet c1, integral_boxSet c2]
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * Real.pi ^ 2 by positivity)
  linarith

end Mode

end CurlInequality

/-- For every field that is smooth up to the walls of the box and has no tangential component on them,
`√2 |∫ a · ∇ × a| ≤ ∫ |∇ × a|²`. -/
theorem curl_inequality {a : Space → Space} (ha : SmoothUpTo boxSet a)
    (hx : ∀ p ∈ boxSet, p 0 = 0 ∨ p 0 = 2 * Real.pi → a p 1 = 0 ∧ a p 2 = 0)
    (hy : ∀ p ∈ boxSet, p 1 = -Real.pi ∨ p 1 = Real.pi → a p 0 = 0 ∧ a p 2 = 0)
    (hz : ∀ p ∈ boxSet, p 2 = 0 ∨ p 2 = Real.pi → a p 0 = 0 ∧ a p 1 = 0) :
    √2 * |∫ p in boxSet, inner ℝ (a p) (curl a p)| ≤ ∫ p in boxSet, ‖curl a p‖ ^ 2 := by
  obtain ⟨b, O, hO, hKO, hab, hb, -⟩ := FieldFlow.exists_cutoff isCompact_boxSet ha
  have h1 : ∀ p ∈ boxSet, curl b p = curl a p := fun p hp => by
    have h2 : b =ᶠ[nhds p] a := Filter.eventuallyEq_of_mem (hO.mem_nhds (hKO hp)) hab
    simp only [curl, h2.fderiv_eq]
  have h3 := curl_inequality_of_contDiff hb (fun p hp h => by rw [hab p (hKO hp)]; exact hx p hp h)
    (fun p hp h => by rw [hab p (hKO hp)]; exact hy p hp h) (fun p hp h => by rw [hab p (hKO hp)]; exact hz p hp h)
  have hm := isCompact_boxSet.measurableSet
  rwa [setIntegral_congr_fun hm fun p hp => by rw [hab p (hKO hp), h1 p hp],
    setIntegral_congr_fun (f := fun p => ‖curl b p‖ ^ 2) (g := fun p => ‖curl a p‖ ^ 2) hm
      fun p hp => by simp only [h1 p hp]] at h3

end PlasmaEnergy
