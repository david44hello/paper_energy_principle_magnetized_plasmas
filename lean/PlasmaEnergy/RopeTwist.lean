-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.ParameterIntegral

public section

/-!
# A form on the plane whose derivative is small near the origin

Let `ρ(s) = -2 q³ B s/(1 + q² s)²`. On the plane, with `W × w` for the determinant of two vectors, the form
`m(W) (W × w)` with `m(W) = ∫_0^1 ρ(τ² |W|²) τ dτ` has the exterior derivative `ρ(|W|²)`. For two points `p`, `U` let
`Ψ(p, U)` be its integral along the segment from `p` to `U`. The derivative of `Ψ` in `U` differs from the form at `U` by
the integral of `ρ` over a thin triangle.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy.RopeTwist

open ParameterIntegral

/-- The determinant of two vectors of the plane. -/
@[expose] def crs (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The scalar product of two vectors of the plane. -/
@[expose] def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- The density `ρ`. -/
@[expose] noncomputable def dens (B q s : ℝ) : ℝ := -(2 * q ^ 3 * B * s) / (1 + q ^ 2 * s) ^ 2

/-- The derivative of the density. -/
@[expose] noncomputable def densDeriv (B q s : ℝ) : ℝ := -(2 * q ^ 3 * B * (1 - q ^ 2 * s)) / (1 + q ^ 2 * s) ^ 3

/-- The coefficient `m` of the form. -/
@[expose] noncomputable def coef (B q : ℝ) (W : ℂ) : ℝ := ∫ τ in (0 : ℝ)..1, dens B q (τ ^ 2 * dot W W) * τ

/-- The integral `Ψ` of the form along the segment from `p` to `U`. -/
@[expose] noncomputable def chord (B q : ℝ) (x : ℂ × ℂ) : ℝ :=
  (∫ σ in (0 : ℝ)..1, coef B q (x.1 + σ • (x.2 - x.1))) * crs x.1 x.2

variable {B q : ℝ}

theorem dot_self_nonneg (W : ℂ) : 0 ≤ dot W W := by
  rw [dot, ← pow_two, ← pow_two]; positivity

theorem dot_self (W : ℂ) : dot W W = ‖W‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, dot]

theorem hasDerivAt_dens {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (dens B q) (densDeriv B q s) s := by
  have h0 : (1 + q ^ 2 * s) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => -(2 * q ^ 3 * B * s)) (-(2 * q ^ 3 * B)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * q ^ 3 * B)).fun_neg
  have h2 : HasDerivAt (fun s : ℝ => (1 + q ^ 2 * s) ^ 2) (2 * (1 + q ^ 2 * s) * q ^ 2) s := by
    have h3 : HasDerivAt (fun s : ℝ => 1 + q ^ 2 * s) (q ^ 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (q ^ 2)).const_add 1
    exact (h3.fun_pow 2).congr_deriv (by push_cast; ring)
  refine (h1.fun_div h2 (pow_ne_zero 2 h0)).congr_deriv ?_
  rw [densDeriv]
  field_simp
  ring

/-- The derivative under the integral, in one variable. -/
theorem hasDerivAt_param {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {F' : ℝ → ℝ}
    (h : ∀ τ, HasDerivAt (fun t => F (t, τ)) (F' τ) 0) :
    HasDerivAt (fun t => ∫ τ in (0 : ℝ)..1, F (t, τ)) (∫ τ in (0 : ℝ)..1, F' τ) 0 := by
  have h1 := (hasFDerivAt_integral hF 0 1 (0 : ℝ)).hasDerivAt
  refine h1.congr_deriv ?_
  have hc : Continuous fun τ : ℝ => partialDerivative F ((0 : ℝ), τ) :=
    (contDiff_partialDerivative hF).continuous.comp (by fun_prop)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  exact (partial_hasFDerivAt hF (0 : ℝ) τ).hasDerivAt.unique (h τ)

theorem contDiff_dens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x, 0 ≤ f x) : ContDiff ℝ ∞ fun x => dens B q (f x) := by
  unfold dens
  refine ((contDiff_const.mul hf).neg).div ((contDiff_const.add (contDiff_const.mul hf)).pow 2) fun x => ?_
  have := h0 x
  positivity

theorem contDiff_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => dot (f x) (g x) :=
  ((Complex.reCLM.contDiff.comp hf).mul (Complex.reCLM.contDiff.comp hg)).add
    ((Complex.imCLM.contDiff.comp hf).mul (Complex.imCLM.contDiff.comp hg))

theorem contDiff_crs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => crs (f x) (g x) :=
  ((Complex.reCLM.contDiff.comp hf).mul (Complex.imCLM.contDiff.comp hg)).sub
    ((Complex.imCLM.contDiff.comp hf).mul (Complex.reCLM.contDiff.comp hg))

theorem contDiff_coef (B q : ℝ) : ContDiff ℝ ∞ (coef B q) := by
  have h : ContDiff ℝ ∞ fun z : ℂ × ℝ => dens B q (z.2 ^ 2 * dot z.1 z.1) * z.2 :=
    (contDiff_dens ((contDiff_snd.pow 2).mul (contDiff_dot contDiff_fst contDiff_fst))
      fun z => mul_nonneg (sq_nonneg _) (dot_self_nonneg _)).mul contDiff_snd
  exact contDiff_integral h 0 1

theorem contDiff_chord (B q : ℝ) : ContDiff ℝ ∞ (chord B q) := by
  have h1 : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × ℝ => coef B q (z.1.1 + z.2 • (z.1.2 - z.1.1)) :=
    (contDiff_coef B q).comp ((contDiff_fst.comp contDiff_fst).add
      (contDiff_snd.smul ((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst))))
  exact (contDiff_integral h1 0 1).mul (contDiff_crs contDiff_fst contDiff_snd)

/-- The coefficient is a function of `|W|²`, and `2 m + 2 |W|² m' = ρ`. -/
theorem exists_deriv_coef (B q : ℝ) (W : ℂ) : ∃ N : ℝ, 2 * coef B q W + 2 * dot W W * N = dens B q (dot W W) ∧
    ∀ v : ℂ, HasDerivAt (fun t : ℝ => coef B q (W + t • v)) (2 * dot W v * N) 0 := by
  have hW := dot_self_nonneg W
  refine ⟨∫ τ in (0 : ℝ)..1, densDeriv B q (τ ^ 2 * dot W W) * τ ^ 3, ?_, fun v => ?_⟩
  · -- the fundamental theorem for `τ² ρ(τ² |W|²)`
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => τ ^ 2 * dens B q (τ ^ 2 * dot W W))
        (2 * (dens B q (τ ^ 2 * dot W W) * τ) + 2 * dot W W * (densDeriv B q (τ ^ 2 * dot W W) * τ ^ 3)) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
      have h2 := (hasDerivAt_dens (B := B) (q := q) (mul_nonneg (sq_nonneg τ) hW)).comp τ
        (h1.mul_const (dot W W))
      refine (h1.fun_mul h2).congr_deriv ?_
      simp only [Function.comp_apply]
      ring
    have hc1 : Continuous fun τ : ℝ => dens B q (τ ^ 2 * dot W W) * τ :=
      ((contDiff_dens ((contDiff_id.pow 2).mul contDiff_const)
        fun τ => mul_nonneg (sq_nonneg _) hW).continuous).mul continuous_id
    have hc2 : Continuous fun τ : ℝ => densDeriv B q (τ ^ 2 * dot W W) * τ ^ 3 := by
      unfold densDeriv
      refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun τ => ?_) (by fun_prop)
      positivity
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun τ _ => hd τ)
      ((((hc1.const_mul 2).add (hc2.const_mul (2 * dot W W)))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add ((hc1.const_mul 2).intervalIntegrable 0 1)
      ((hc2.const_mul (2 * dot W W)).intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h3
    rw [coef, h3]
    simp
  · have hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => dens B q (z.2 ^ 2 * dot (W + z.1 • v) (W + z.1 • v)) * z.2 := by
      have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => W + z.1 • v :=
        contDiff_const.add (contDiff_fst.smul contDiff_const)
      exact (contDiff_dens ((contDiff_snd.pow 2).mul (contDiff_dot h1 h1))
        fun z => mul_nonneg (sq_nonneg _) (dot_self_nonneg _)).mul contDiff_snd
    have h := hasDerivAt_param hF
      (F' := fun τ => 2 * dot W v * (densDeriv B q (τ ^ 2 * dot W W) * τ ^ 3)) fun τ => ?_
    · rw [intervalIntegral.integral_const_mul] at h
      exact h
    · have h1 : HasDerivAt (fun t : ℝ => τ ^ 2 * dot (W + t • v) (W + t • v)) (τ ^ 2 * (2 * dot W v)) 0 := by
        have hre : HasDerivAt (fun t : ℝ => (W + t • v).re) v.re 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add W.re
        have him : HasDerivAt (fun t : ℝ => (W + t • v).im) v.im 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add W.im
        refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).const_mul (τ ^ 2)).congr_deriv ?_
        rw [zero_smul, add_zero, dot]
        ring
      have h2 : HasDerivAt (dens B q) (densDeriv B q (τ ^ 2 * dot W W)) (τ ^ 2 * dot (W + (0 : ℝ) • v) (W + (0 : ℝ) • v)) := by
        rw [zero_smul, add_zero]
        exact hasDerivAt_dens (mul_nonneg (sq_nonneg τ) hW)
      refine ((h2.comp (0 : ℝ) h1).mul_const τ).congr_deriv ?_
      ring

theorem fderiv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {d : F} (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun t : ℝ => f (x + t • v)) d 0) :
    fderiv ℝ f x v = d := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

/-- The exterior derivative of the form `m(W) (W × w)` is `ρ(|W|²)`. -/
theorem coef_identity (B q : ℝ) (W u v : ℂ) : 2 * coef B q W * crs u v + fderiv ℝ (coef B q) W u * crs W v
    - fderiv ℝ (coef B q) W v * crs W u = dens B q (dot W W) * crs u v := by
  obtain ⟨N, hN, hd⟩ := exists_deriv_coef B q W
  have hdiff := (contDiff_coef B q).differentiable (by simp) W
  rw [fderiv_line hdiff (hd u), fderiv_line hdiff (hd v), ← hN]
  simp only [crs, dot]
  ring

/-- **The derivative of the integral along the segment** in its end point. -/
theorem fderiv_chord (B q : ℝ) (p U v : ℂ) : fderiv ℝ (chord B q) (p, U) (0, v) = coef B q U * crs U v
    - (∫ σ in (0 : ℝ)..1, dens B q (dot (p + σ • (U - p)) (p + σ • (U - p))) * σ) * crs (U - p) v := by
  have hm := contDiff_coef B q
  have hdiff : ∀ W, HasFDerivAt (coef B q) (fderiv ℝ (coef B q) W) W := fun W =>
    (hm.differentiable (by simp) W).hasFDerivAt
  have hDc : Continuous (fderiv ℝ (coef B q)) := hm.continuous_fderiv (by simp)
  let W : ℝ → ℂ := fun σ => p + σ • (U - p)
  have hWc : Continuous W := by fun_prop
  have hWd : ∀ σ, HasDerivAt W (U - p) σ := fun σ =>
    (((hasDerivAt_id σ).smul_const (U - p)).const_add p).congr_deriv (one_smul ℝ _)
  -- the derivative along the line `U + t v`
  have h1 : HasDerivAt (fun t : ℝ => ∫ σ in (0 : ℝ)..1, coef B q (p + σ • (U + t • v - p)))
      (∫ σ in (0 : ℝ)..1, fderiv ℝ (coef B q) (W σ) (σ • v)) 0 := by
    refine hasDerivAt_param (F := fun z : ℝ × ℝ => coef B q (p + z.2 • (U + z.1 • v - p))) ?_ fun σ => ?_
    · exact hm.comp (contDiff_const.add (contDiff_snd.smul
        ((contDiff_const.add (contDiff_fst.smul contDiff_const)).sub contDiff_const)))
    · have h2 : HasDerivAt (fun t : ℝ => p + σ • (U + t • v - p)) (σ • v) 0 := by
        have h3 : HasDerivAt (fun t : ℝ => U + t • v - p) v 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add U).sub_const p
        exact (h3.const_smul σ).const_add p
      have h4 : HasFDerivAt (coef B q) (fderiv ℝ (coef B q) (W σ)) (p + σ • (U + (0 : ℝ) • v - p)) := by
        have h5 : p + σ • (U + (0 : ℝ) • v - p) = W σ := by rw [zero_smul, add_zero]
        rw [h5]
        exact hdiff (W σ)
      exact h4.comp_hasDerivAt (0 : ℝ) h2
  have h2 : HasDerivAt (fun t : ℝ => crs p (U + t • v)) (crs p v) 0 := by
    have hre : HasDerivAt (fun t : ℝ => (U + t • v).re) v.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add U.re
    have him : HasDerivAt (fun t : ℝ => (U + t • v).im) v.im 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add U.im
    exact (him.const_mul p.re).fun_sub (hre.const_mul p.im)
  have h3 : fderiv ℝ (chord B q) (p, U) (0, v)
      = (∫ σ in (0 : ℝ)..1, fderiv ℝ (coef B q) (W σ) (σ • v)) * crs p U
        + (∫ σ in (0 : ℝ)..1, coef B q (W σ)) * crs p v := by
    refine fderiv_line ((contDiff_chord B q).differentiable (by simp) _) ?_
    refine ((h1.fun_mul h2).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [zero_smul, add_zero]
      rfl
    · simp [chord]
  -- the fundamental theorem for `σ m(W_σ) (W_σ × v)`
  have hcrs : ∀ σ, HasDerivAt (fun σ => crs (W σ) v) (crs (U - p) v) σ := by
    intro σ
    have hre : HasDerivAt (fun σ => (W σ).re) (U - p).re σ := by
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ (hWd σ)
    have him : HasDerivAt (fun σ => (W σ).im) (U - p).im σ := by
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ (hWd σ)
    exact (hre.mul_const v.im).fun_sub (him.mul_const v.re)
  have hftc : ∀ σ, HasDerivAt (fun σ => σ * (coef B q (W σ) * crs (W σ) v))
      (coef B q (W σ) * crs (W σ) v + σ * (fderiv ℝ (coef B q) (W σ) (U - p) * crs (W σ) v
        + coef B q (W σ) * crs (U - p) v)) σ := by
    intro σ
    have h4 := (hdiff (W σ)).comp_hasDerivAt σ (hWd σ)
    exact ((hasDerivAt_id σ).fun_mul (h4.fun_mul (hcrs σ))).congr_deriv (by simp)
  have hcrsc : ∀ {f g : ℝ → ℂ}, Continuous f → Continuous g → Continuous fun σ => crs (f σ) (g σ) := by
    intro f g hf hg
    exact ((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hg)).sub
      ((Complex.continuous_im.comp hf).mul (Complex.continuous_re.comp hg))
  have hmc : Continuous fun σ => coef B q (W σ) := hm.continuous.comp hWc
  have hDg : Continuous fun σ => fderiv ℝ (coef B q) (W σ) (U - p) := (hDc.comp hWc).clm_apply continuous_const
  have hDv : Continuous fun σ => fderiv ℝ (coef B q) (W σ) (σ • v) :=
    (hDc.comp hWc).clm_apply (continuous_id.smul continuous_const)
  have hWv : Continuous fun σ => crs (W σ) v := hcrsc hWc continuous_const
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun σ _ => hftc σ)
    ((hmc.mul hWv).add (continuous_id.mul ((hDg.mul hWv).add (hmc.mul continuous_const))) |>.intervalIntegrable 0 1)
  have hW1 : W 1 = U := by simp [W]
  simp only [one_mul, zero_mul, sub_zero, hW1] at h5
  rw [h3, ← h5, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun σ _ => ?_
    have h6 := coef_identity B q (W σ) (U - p) v
    have h7 : fderiv ℝ (coef B q) (W σ) (σ • v) = σ * fderiv ℝ (coef B q) (W σ) v := by
      rw [map_smul, smul_eq_mul]
    have h8 : crs p U = crs (W σ) (U - p) := by simp [crs, W]; ring
    have h9 : crs p v = crs (W σ) v - σ * crs (U - p) v := by simp [crs, W]; ring
    change fderiv ℝ (coef B q) (W σ) (σ • v) * crs p U + coef B q (W σ) * crs p v
      = coef B q (W σ) * crs (W σ) v + σ * (fderiv ℝ (coef B q) (W σ) (U - p) * crs (W σ) v
        + coef B q (W σ) * crs (U - p) v) - dens B q (dot (W σ) (W σ)) * σ * crs (U - p) v
    rw [h7, h8, h9]
    linear_combination (-σ) * h6
  · exact ((hmc.mul hWv).add (continuous_id.mul ((hDg.mul hWv).add
      (hmc.mul continuous_const)))).intervalIntegrable 0 1
  · refine Continuous.intervalIntegrable ?_ 0 1
    refine Continuous.mul (Continuous.mul ?_ continuous_id) continuous_const
    exact (contDiff_dens (contDiff_dot contDiff_id contDiff_id) dot_self_nonneg).continuous.comp hWc
  · exact (hDv.mul continuous_const).intervalIntegrable 0 1
  · exact (hmc.mul continuous_const).intervalIntegrable 0 1

/-- The coefficient of the thin triangle. -/
theorem abs_triangle_le (hB : 0 < B) {R : ℝ} {p U : ℂ} (hp : ‖p‖ ≤ R) (hU : ‖U‖ ≤ R) :
    |∫ σ in (0 : ℝ)..1, dens B q (dot (p + σ • (U - p)) (p + σ • (U - p))) * σ| ≤ |q| * B * (q ^ 2 * R ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hbound : ∀ σ ∈ Ioc (0 : ℝ) 1, ‖dens B q (dot (p + σ • (U - p)) (p + σ • (U - p))) * σ‖
      ≤ 2 * |q| * B * (q ^ 2 * R ^ 2) * σ := by
    intro σ hσ
    have hW : ‖p + σ • (U - p)‖ ≤ R := by
      have h1 : p + σ • (U - p) = (1 - σ) • p + σ • U := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hσ.2), Real.norm_of_nonneg hσ.1.le]
      nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hσ.2), mul_le_mul_of_nonneg_left hU hσ.1.le]
    set s := dot (p + σ • (U - p)) (p + σ • (U - p)) with hs
    have hs0 : 0 ≤ s := dot_self_nonneg _
    have hsR : s ≤ R ^ 2 := by
      rw [hs, dot_self]
      exact pow_le_pow_left₀ (norm_nonneg _) hW 2
    rw [norm_mul, Real.norm_of_nonneg hσ.1.le]
    refine mul_le_mul_of_nonneg_right ?_ hσ.1.le
    have hden : 1 ≤ (1 + q ^ 2 * s) ^ 2 := one_le_pow₀ (by nlinarith [mul_nonneg (sq_nonneg q) hs0])
    have hnum : |-(2 * q ^ 3 * B * s)| = 2 * |q| * B * (q ^ 2 * s) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hB, abs_of_nonneg hs0, abs_two]
      have : |q| ^ 3 = |q| * q ^ 2 := by rw [pow_succ', sq_abs]
      rw [this]; ring
    rw [dens, Real.norm_eq_abs, abs_div, hnum, abs_of_nonneg (by positivity : 0 ≤ (1 + q ^ 2 * s) ^ 2)]
    refine (div_le_self (by positivity) hden).trans ?_
    gcongr
  have hcont : Continuous fun σ : ℝ => 2 * |q| * B * (q ^ 2 * R ^ 2) * σ := by fun_prop
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Filter.Eventually.of_forall hbound) (hcont.intervalIntegrable 0 1)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The coefficient in terms of the integral that appears in the vector potential of the rope. -/
theorem coef_eq (B q : ℝ) (W : ℂ) : coef B q W
    = q * B / (1 + q ^ 2 * dot W W) - q * B * ∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * dot W W * σ)⁻¹ := by
  set s := dot W W with hs
  have hs0 : 0 ≤ s := dot_self_nonneg W
  have hpos : ∀ τ : ℝ, 0 < 1 + q ^ 2 * s * τ ^ 2 := fun τ => by positivity
  -- the substitution `σ = τ²`
  have hsub : ∫ τ in (0 : ℝ)..1, (1 + q ^ 2 * s * τ ^ 2)⁻¹ * (2 * τ)
      = ∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * s * σ)⁻¹ := by
    have h := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := 1) (f := fun τ : ℝ => τ ^ 2)
      (f' := fun τ => 2 * τ) (g := fun σ : ℝ => (1 + q ^ 2 * s * σ)⁻¹) (by fun_prop)
      (fun τ _ => by simpa using (hasDerivAt_pow 2 τ).hasDerivWithinAt) (by fun_prop) (by
        refine ContinuousOn.inv₀ (by fun_prop) ?_
        rintro σ ⟨τ, -, rfl⟩
        exact (hpos τ).ne')
    simpa using h
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => τ ^ 2 / (1 + q ^ 2 * s * τ ^ 2))
      (2 * τ / (1 + q ^ 2 * s * τ ^ 2) ^ 2) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    have h2 := (h1.const_mul (q ^ 2 * s)).const_add 1
    refine (h1.fun_div h2 (hpos τ).ne').congr_deriv ?_
    congr 1
    ring
  have hc1 : Continuous fun τ : ℝ => (1 + q ^ 2 * s * τ ^ 2)⁻¹ * (2 * τ) :=
    (Continuous.inv₀ (by fun_prop) fun τ => (hpos τ).ne').mul (by fun_prop)
  have hc2 : Continuous fun τ : ℝ => 2 * τ / (1 + q ^ 2 * s * τ ^ 2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun τ => (pow_pos (hpos τ) 2).ne'
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun τ _ => hd τ)
    (hc2.intervalIntegrable 0 1)
  rw [← hsub, coef, ← hs]
  have h4 : ∀ τ : ℝ, dens B q (τ ^ 2 * s) * τ
      = q * B * (2 * τ / (1 + q ^ 2 * s * τ ^ 2) ^ 2) - q * B * ((1 + q ^ 2 * s * τ ^ 2)⁻¹ * (2 * τ)) := by
    intro τ
    have h5 := (hpos τ).ne'
    have h6 : 1 + q ^ 2 * (τ ^ 2 * s) = 1 + q ^ 2 * s * τ ^ 2 := by ring
    rw [dens, h6]
    field_simp
    ring
  simp only [h4]
  rw [intervalIntegral.integral_sub ((hc2.const_mul _).intervalIntegrable 0 1)
    ((hc1.const_mul _).intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h3]
  ring

end PlasmaEnergy.RopeTwist
