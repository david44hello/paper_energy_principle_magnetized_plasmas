-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Defs

public section

/-!
# The functions of Proposition 7

With `ν = γ/(γ - 1)` and `B = 1 + b`, every number `c > c_*` is `c = c_* + B (σ - 1 - log σ)` for exactly one `σ` in `(0, 1)`.
At the height `Z₁ + s` the pressure is `B^ν w^ν` with `w = [σ - s/ν]_+`, and `β = B^ν φ` with `φ = σ^ν exp (-s) - w^ν`. So
the integrals of equation (16) are multiples of `ℓ(σ) = ∫ w^(ν-1) φ^(-1/2) ds` and `m(σ) = ∫ φ^(1/2) ds`, integrals over the
fixed half line `s > 0`. The derivative of `m` is `(ν/2) (1/σ - 1) ℓ`.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace DrainFunctions

/-! ## The integrands in the variables `σ` and `s` -/

/-- The function `w = [σ - s/ν]_+`. -/
noncomputable def legWidth (ν σ s : ℝ) : ℝ := max 0 (σ - s / ν)

/-- The function `φ = σ^ν exp (-s) - w^ν`. -/
noncomputable def legField (ν σ s : ℝ) : ℝ := σ ^ ν * Real.exp (-s) - legWidth ν σ s ^ ν

/-- The integral `ℓ(σ)`. -/
noncomputable def legLength (ν σ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)

/-- The integral `m(σ)`. -/
noncomputable def legEnergy (ν σ : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), legField ν σ s ^ (1 / 2 : ℝ)

theorem legWidth_nonneg (ν σ s : ℝ) : 0 ≤ legWidth ν σ s := le_max_left _ _

/-- The derivative of `u ↦ [u]_+^ν`. -/
theorem hasDerivAt_max_rpow {ν : ℝ} (hν : 1 < ν) (u : ℝ) :
    HasDerivAt (fun v : ℝ => (max 0 v) ^ ν) (ν * (max 0 u) ^ (ν - 1)) u := by
  have hmax : Continuous fun v : ℝ => max 0 v := continuous_const.max continuous_id
  have hcont : Continuous fun v : ℝ => (max 0 v) ^ ν :=
    hmax.rpow_const (fun _ => Or.inr (by linarith))
  have hcont' : Continuous fun v : ℝ => ν * (max 0 v) ^ (ν - 1) :=
    continuous_const.mul (hmax.rpow_const (fun _ => Or.inr (by linarith)))
  have hne : ∀ v ≠ (0 : ℝ), HasDerivAt (fun v : ℝ => (max 0 v) ^ ν) (ν * (max 0 v) ^ (ν - 1)) v := by
    intro v hv
    rcases lt_or_gt_of_ne hv with h | h
    · have h1 : (fun v : ℝ => (max 0 v) ^ ν) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with z hz
        rw [max_eq_left (le_of_lt hz), Real.zero_rpow (by linarith)]
      have h2 := (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq h1
      rwa [max_eq_left h.le, Real.zero_rpow (by linarith), mul_zero]
    · have h1 : (fun v : ℝ => (max 0 v) ^ ν) =ᶠ[𝓝 v] fun z => z ^ ν := by
        filter_upwards [Ioi_mem_nhds h] with z hz
        rw [max_eq_right (le_of_lt hz)]
      have h2 := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl h.ne')).congr_of_eventuallyEq h1
      rwa [max_eq_right h.le]
  by_cases hu : u = 0
  · subst hu
    exact hasDerivAt_of_hasDerivAt_of_ne hne hcont.continuousAt hcont'.continuousAt
  · exact hne u hu

/-- The lower bound `φ ≥ σ^ν (1 - σ) s/(ν + s) exp (-s)`. -/
theorem legField_ge {ν σ s : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hs : 0 ≤ s) :
    σ ^ ν * (1 - σ) * (s / (ν + s)) * Real.exp (-s) ≤ legField ν σ s := by
  have hν0 : 0 < ν := by linarith
  have hνs : 0 < ν + s := by linarith
  set q : ℝ := s / (ν + s) with hq
  have hq0 : 0 ≤ q := div_nonneg hs hνs.le
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hνs]; linarith
  have hqs : q ≤ s / ν := div_le_div_of_nonneg_left hs hν0 (by linarith)
  set r : ℝ := 1 - (1 - σ) * q with hr
  have hr1 : r ≤ 1 := by nlinarith
  have hr0 : 0 < r := by nlinarith
  have hexp : 1 - s / ν ≤ Real.exp (-(s / ν)) := by
    have := Real.add_one_le_exp (-(s / ν)); linarith
  have hσν : 0 < σ ^ ν := Real.rpow_pos_of_pos h0 ν
  have hw : legWidth ν σ s ≤ σ * Real.exp (-(s / ν)) * r := by
    refine max_le (by positivity) ?_
    by_cases ht : 0 ≤ 1 - s / ν
    · have h2 : σ * (1 - s / ν) * r ≤ σ * Real.exp (-(s / ν)) * r := by gcongr
      refine le_trans ?_ h2
      have h3 : 0 ≤ s / ν := div_nonneg hs hν0.le
      have h4 : 1 - s / ν - (1 - σ) * (s / ν) ≤ (1 - s / ν) * r := by
        rw [hr]
        nlinarith [mul_nonneg h3 (mul_nonneg (sub_nonneg.2 h1.le) hq0),
          mul_le_mul_of_nonneg_left hqs (sub_nonneg.2 h1.le)]
      have h5 := mul_le_mul_of_nonneg_left h4 h0.le
      nlinarith [mul_nonneg h3 (sq_nonneg (1 - σ))]
    · have : σ - s / ν ≤ 0 := by linarith
      exact this.trans (by positivity)
  have hw2 : legWidth ν σ s ^ ν ≤ σ ^ ν * Real.exp (-s) * r := by
    calc legWidth ν σ s ^ ν ≤ (σ * Real.exp (-(s / ν)) * r) ^ ν :=
          Real.rpow_le_rpow (legWidth_nonneg _ _ _) hw hν0.le
      _ = σ ^ ν * Real.exp (-s) * r ^ ν := by
          rw [Real.mul_rpow (by positivity) hr0.le, Real.mul_rpow h0.le (Real.exp_pos _).le,
            ← Real.exp_mul]
          congr 3
          field_simp
      _ ≤ σ ^ ν * Real.exp (-s) * r := by
          gcongr
          calc r ^ ν ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hν.le
            _ = r := Real.rpow_one r
  unfold legField
  have : σ ^ ν * Real.exp (-s) * r =
      σ ^ ν * Real.exp (-s) - σ ^ ν * (1 - σ) * q * Real.exp (-s) := by rw [hr]; ring
  linarith

theorem legField_pos {ν σ s : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hs : 0 < s) :
    0 < legField ν σ s := by
  refine lt_of_lt_of_le ?_ (legField_ge hν h0 h1 hs.le)
  have hν0 : 0 < ν := by linarith
  have : 0 < 1 - σ := by linarith
  have := Real.rpow_pos_of_pos h0 ν
  positivity

theorem legField_le {ν σ s : ℝ} : legField ν σ s ≤ σ ^ ν * Real.exp (-s) := by
  have := Real.rpow_nonneg (legWidth_nonneg ν σ s) ν
  unfold legField
  linarith

theorem legField_zero {ν σ : ℝ} (h0 : 0 < σ) : legField ν σ 0 = 0 := by
  simp [legField, legWidth, max_eq_right h0.le]

/-- The function that dominates the integrands. -/
noncomputable def legBound (ν s : ℝ) : ℝ :=
  Real.exp (-(s / 2)) * (ν * s ^ (-(1 / 2) : ℝ) + s ^ (1 / 2 : ℝ))

theorem integrableOn_legBound (ν : ℝ) : IntegrableOn (legBound ν) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos (by norm_num)
  have h2 : IntegrableOn (fun s : ℝ => s ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos (by norm_num)
  have h3 : IntegrableOn (fun s : ℝ => ν * (s ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ (1 : ℝ))) +
      s ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ (1 : ℝ))) (Ioi 0) := (h1.const_mul ν).add h2
  refine h3.congr_fun ?_ measurableSet_Ioi
  intro s _
  have : Real.exp (-(1 / 2 : ℝ) * s ^ (1 : ℝ)) = Real.exp (-(s / 2)) := by
    rw [Real.rpow_one]; congr 1; ring
  simp only [legBound, this]
  ring

/-- The bound of `φ^(-1/2)`. -/
theorem legField_rpow_neg_le {ν σ s : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hs : 0 < s) :
    legField ν σ s ^ (-(1 / 2) : ℝ) ≤ (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) *
      (Real.exp s * legBound ν s) := by
  have hν0 : 0 < ν := by linarith
  have hσ1 : 0 < 1 - σ := by linarith
  have hσν := Real.rpow_pos_of_pos h0 ν
  have hνs : 0 < ν + s := by linarith
  have hlow : 0 < σ ^ ν * (1 - σ) * (s / (ν + s)) * Real.exp (-s) := by positivity
  refine (Real.rpow_le_rpow_of_nonpos hlow (legField_ge hν h0 h1 hs.le) (by norm_num)).trans ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (by positivity) (by positivity),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp : Real.exp (-s) ^ (-(1 / 2) : ℝ) = Real.exp s * Real.exp (-(s / 2)) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hdiv : (s / (ν + s)) ^ (-(1 / 2) : ℝ) ≤ ν * s ^ (-(1 / 2) : ℝ) + s ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hs.le hνs.le, Real.rpow_neg hνs.le, div_inv_eq_mul]
    have h2 : (ν + s) ^ (1 / 2 : ℝ) ≤ ν + s := by
      calc (ν + s) ^ (1 / 2 : ℝ) ≤ (ν + s) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = ν + s := Real.rpow_one _
    have h3 : s ^ (1 / 2 : ℝ) = s ^ (-(1 / 2) : ℝ) * s := by
      rw [← Real.rpow_add_one hs.ne']; norm_num
    calc s ^ (-(1 / 2) : ℝ) * (ν + s) ^ (1 / 2 : ℝ) ≤ s ^ (-(1 / 2) : ℝ) * (ν + s) := by gcongr
      _ = ν * s ^ (-(1 / 2) : ℝ) + s ^ (1 / 2 : ℝ) := by rw [h3]; ring
  rw [hexp, legBound]
  calc (s / (ν + s)) ^ (-(1 / 2) : ℝ) * (Real.exp s * Real.exp (-(s / 2)))
      ≤ (ν * s ^ (-(1 / 2) : ℝ) + s ^ (1 / 2 : ℝ)) * (Real.exp s * Real.exp (-(s / 2))) := by gcongr
    _ = _ := by ring

/-- The bound of `w^(ν-1)`. -/
theorem legWidth_rpow_le {ν σ s : ℝ} (hν : 1 < ν) (h1 : σ ≤ 1) (hs : 0 ≤ s) :
    legWidth ν σ s ^ (ν - 1) ≤ Real.exp ν * Real.exp (-s) := by
  have hν0 : 0 < ν := by linarith
  rw [← Real.exp_add]
  by_cases h : ν ≤ s
  · have : σ - s / ν ≤ 0 := by
      have : 1 ≤ s / ν := (one_le_div hν0).2 h
      linarith
    rw [legWidth, max_eq_left this, Real.zero_rpow (by linarith)]
    positivity
  · have h2 : legWidth ν σ s ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ s / ν := by positivity
      linarith)
    calc legWidth ν σ s ^ (ν - 1) ≤ 1 := Real.rpow_le_one (legWidth_nonneg _ _ _) h2 (by linarith)
      _ ≤ Real.exp (ν + -s) := Real.one_le_exp (by linarith)

/-- The bound of the integrand of `ℓ`. -/
theorem legLength_integrand_le {ν σ s : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hs : 0 < s) :
    legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ) ≤
      (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) * (Real.exp ν * legBound ν s) := by
  have hf := legField_pos hν h0 h1 hs
  calc legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)
      ≤ (Real.exp ν * Real.exp (-s)) * ((σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) *
          (Real.exp s * legBound ν s)) :=
        mul_le_mul (legWidth_rpow_le hν h1.le hs.le) (legField_rpow_neg_le hν h0 h1 hs)
          (by positivity) (by positivity)
    _ = (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) * (Real.exp ν * legBound ν s) *
          (Real.exp (-s) * Real.exp s) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

/-! ## Convergence, continuity, and the derivative of `m` -/

theorem continuous_legWidth_right (ν σ : ℝ) : Continuous (legWidth ν σ) := by
  unfold legWidth; fun_prop

theorem continuous_legWidth_left (ν s : ℝ) : Continuous fun σ => legWidth ν σ s := by
  unfold legWidth; fun_prop

theorem continuous_legField_right {ν : ℝ} (hν : 1 < ν) (σ : ℝ) : Continuous (legField ν σ) := by
  have h := (continuous_legWidth_right ν σ).rpow_const (p := ν) (fun _ => Or.inr (by linarith))
  unfold legField
  fun_prop

theorem continuous_legField_left {ν : ℝ} (hν : 1 < ν) (s : ℝ) : Continuous fun σ => legField ν σ s := by
  have h := (continuous_legWidth_left ν s).rpow_const (p := ν) (fun _ => Or.inr (by linarith))
  have h2 : Continuous fun σ : ℝ => σ ^ ν := continuous_id.rpow_const (fun _ => Or.inr (by linarith))
  unfold legField
  fun_prop

theorem aestronglyMeasurable_legLength {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    AEStronglyMeasurable (fun s => legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ((continuous_legWidth_right ν σ).rpow_const (fun _ => Or.inr (by linarith))).continuousOn.mul ?_
  exact (continuous_legField_right hν σ).continuousOn.rpow_const
    (fun s hs => Or.inl (legField_pos hν h0 h1 hs).ne')

theorem legLength_integrand_nonneg {ν σ s : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hs : 0 < s) :
    0 ≤ legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ) :=
  mul_nonneg (Real.rpow_nonneg (legWidth_nonneg _ _ _) _)
    (Real.rpow_nonneg (legField_pos hν h0 h1 hs).le _)

theorem integrableOn_legLength {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun s => legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
  refine Integrable.mono' (((integrableOn_legBound ν).const_mul (Real.exp ν)).const_mul
    ((σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ))) (aestronglyMeasurable_legLength hν h0 h1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (legLength_integrand_nonneg hν h0 h1 hs)]
  exact legLength_integrand_le hν h0 h1 hs

/-- The factor `(σ^ν (1 - σ))^(-1/2)` is bounded on compact intervals. -/
theorem legFactor_le {ν σ σ₁ σ₂ : ℝ} (hν : 1 < ν) (h0 : 0 < σ₁) (h1 : σ₂ < 1) (h : σ ∈ Ioo σ₁ σ₂) :
    (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) ≤ (σ₁ ^ ν * (1 - σ₂)) ^ (-(1 / 2) : ℝ) := by
  have h2 : 0 < 1 - σ₂ := by linarith
  have h3 := Real.rpow_pos_of_pos h0 ν
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  refine mul_le_mul (Real.rpow_le_rpow h0.le h.1.le (by linarith)) (by linarith [h.2]) h2.le
    (Real.rpow_nonneg (h0.trans h.1).le _)

theorem continuousAt_legLength {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    ContinuousAt (legLength ν) σ := by
  obtain ⟨σ₁, h01, h1σ⟩ := exists_between h0
  obtain ⟨σ₂, hσ2, h21⟩ := exists_between h1
  have hnhds : Ioo σ₁ σ₂ ∈ 𝓝 σ := Ioo_mem_nhds h1σ hσ2
  unfold legLength
  refine continuousAt_of_dominated
    (bound := fun s => (σ₁ ^ ν * (1 - σ₂)) ^ (-(1 / 2) : ℝ) * (Real.exp ν * legBound ν s)) ?_ ?_
    (((integrableOn_legBound ν).const_mul _).const_mul _) ?_
  · filter_upwards [hnhds] with x hx
    exact aestronglyMeasurable_legLength hν (h01.trans hx.1) (hx.2.trans h21)
  · filter_upwards [hnhds] with x hx
    have hx0 := h01.trans hx.1
    have hx1 := hx.2.trans h21
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [Real.norm_of_nonneg (legLength_integrand_nonneg hν hx0 hx1 hs)]
    refine (legLength_integrand_le hν hx0 hx1 hs).trans ?_
    refine mul_le_mul_of_nonneg_right (legFactor_le hν h01 h21 hx) ?_
    have := (legLength_integrand_nonneg hν h0 h1 hs).trans (legLength_integrand_le hν h0 h1 hs)
    have hσ1 : 0 < 1 - σ := by linarith
    have hpos : 0 < (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h0 _) hσ1) _
    exact nonneg_of_mul_nonneg_right this hpos
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ((continuous_legWidth_left ν s).continuousAt.rpow_const (Or.inr (by linarith))).mul
      ((continuous_legField_left hν s).continuousAt.rpow_const (Or.inl (legField_pos hν h0 h1 hs).ne'))

theorem legEnergy_integrand_le {ν σ s : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hs : 0 < s) :
    legField ν σ s ^ (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * s) := by
  have h2 : legField ν σ s ≤ Real.exp (-s) := by
    refine legField_le.trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one h0.le h1.le (by linarith))
  calc legField ν σ s ^ (1 / 2 : ℝ) ≤ Real.exp (-s) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (legField_pos hν h0 h1 hs).le h2 (by norm_num)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

theorem aestronglyMeasurable_legEnergy {ν : ℝ} (hν : 1 < ν) (σ : ℝ) :
    AEStronglyMeasurable (fun s => legField ν σ s ^ (1 / 2 : ℝ)) (volume.restrict (Ioi 0)) :=
  ((continuous_legField_right hν σ).rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable

theorem integrableOn_legEnergy {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun s => legField ν σ s ^ (1 / 2 : ℝ)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) 0)
    (aestronglyMeasurable_legEnergy hν σ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (legField_pos hν h0 h1 hs).le _)]
  exact legEnergy_integrand_le hν h0 h1 hs

/-- The integral `m` is at most `2`. -/
theorem legEnergy_le {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) : legEnergy ν σ ≤ 2 := by
  have h2 := integral_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) 0
  have h3 : legEnergy ν σ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s) :=
    setIntegral_mono_on (integrableOn_legEnergy hν h0 h1)
      (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) 0) measurableSet_Ioi
      (fun s hs => legEnergy_integrand_le hν h0 h1 hs)
  rw [h2] at h3
  norm_num at h3
  exact h3

theorem legEnergy_pos {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) : 0 < legEnergy ν σ := by
  unfold legEnergy
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_legEnergy hν h0 h1)]
  · have : Ioi (0 : ℝ) ⊆ Function.support (fun s => legField ν σ s ^ (1 / 2 : ℝ)) ∩ Ioi 0 :=
      fun s hs => ⟨(Real.rpow_pos_of_pos (legField_pos hν h0 h1 hs) _).ne', hs⟩
    refine lt_of_lt_of_le ?_ (measure_mono this)
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.rpow_nonneg (legField_pos hν h0 h1 hs).le _

theorem legLength_pos {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) : 0 < legLength ν σ := by
  have hν0 : 0 < ν := by linarith
  unfold legLength
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_legLength hν h0 h1)]
  · have : Ioo (0 : ℝ) (ν * σ) ⊆ Function.support
        (fun s => legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)) ∩ Ioi 0 := by
      intro s hs
      refine ⟨(mul_pos (Real.rpow_pos_of_pos ?_ _)
        (Real.rpow_pos_of_pos (legField_pos hν h0 h1 hs.1) _)).ne', hs.1⟩
      have : s / ν < σ := by rw [div_lt_iff₀ hν0]; linarith [hs.2]
      exact lt_max_of_lt_right (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono this)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    have := mul_pos hν0 h0
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact legLength_integrand_nonneg hν h0 h1 hs

/-- The derivative of `φ` with respect to `σ`. -/
theorem hasDerivAt_legField_left {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (s : ℝ) :
    HasDerivAt (fun x => legField ν x s)
      (ν * σ ^ (ν - 1) * Real.exp (-s) - ν * legWidth ν σ s ^ (ν - 1)) σ := by
  have h1 := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl h0.ne')).mul_const (Real.exp (-s))
  have h2 : HasDerivAt (fun x : ℝ => x - s / ν) 1 σ := (hasDerivAt_id σ).sub_const _
  have h3 := (hasDerivAt_max_rpow hν (σ - s / ν)).comp σ h2
  rw [mul_one] at h3
  exact h1.sub h3

/-- The derivative of `φ` with respect to `s`. -/
theorem hasDerivAt_legField_right {ν : ℝ} (hν : 1 < ν) (σ s : ℝ) :
    HasDerivAt (legField ν σ) (legWidth ν σ s ^ (ν - 1) - σ ^ ν * Real.exp (-s)) s := by
  have hν0 : ν ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => σ ^ ν * Real.exp (-x)) (σ ^ ν * (Real.exp (-s) * -1)) s :=
    ((hasDerivAt_neg s).exp).const_mul _
  have h2 : HasDerivAt (fun x : ℝ => σ - x / ν) (-(1 / ν)) s := by
    simpa using ((hasDerivAt_id s).div_const ν).const_sub σ
  have h3 := (hasDerivAt_max_rpow hν (σ - s / ν)).comp s h2
  have h4 : HasDerivAt (legField ν σ) (σ ^ ν * (Real.exp (-s) * -1) -
      ν * legWidth ν σ s ^ (ν - 1) * -(1 / ν)) s := h1.sub h3
  convert h4 using 1
  field_simp
  ring

/-- The integral of the derivative of `φ^(1/2)` with respect to `s` is zero. -/
theorem integral_legField_deriv {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun s => σ ^ ν * Real.exp (-s) * legField ν σ s ^ (-(1 / 2) : ℝ)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (legWidth ν σ s ^ (ν - 1) - σ ^ ν * Real.exp (-s)) *
        legField ν σ s ^ (-(1 / 2) : ℝ) = 0 := by
  have hσν := Real.rpow_pos_of_pos h0 ν
  have hint : IntegrableOn (fun s => σ ^ ν * Real.exp (-s) * legField ν σ s ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_legBound ν).const_mul
      (σ ^ ν * (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (by fun_prop) ?_
      exact (continuous_legField_right hν σ).continuousOn.rpow_const
        (fun s hs => Or.inl (legField_pos hν h0 h1 hs).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hf := legField_pos hν h0 h1 hs
      rw [Real.norm_of_nonneg (by positivity)]
      calc σ ^ ν * Real.exp (-s) * legField ν σ s ^ (-(1 / 2) : ℝ)
          ≤ σ ^ ν * Real.exp (-s) * ((σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) *
            (Real.exp s * legBound ν s)) := by
              gcongr; exact legField_rpow_neg_le hν h0 h1 hs
        _ = σ ^ ν * (σ ^ ν * (1 - σ)) ^ (-(1 / 2) : ℝ) * legBound ν s *
            (Real.exp (-s) * Real.exp s) := by ring
        _ = _ := by rw [← Real.exp_add]; simp
  refine ⟨hint, ?_⟩
  have hint2 : IntegrableOn (fun s => (legWidth ν σ s ^ (ν - 1) - σ ^ ν * Real.exp (-s)) *
        legField ν σ s ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
    refine ((integrableOn_legLength hν h0 h1).sub hint).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]
    ring
  have hlim : Tendsto (fun s => legField ν σ s ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact Real.rpow_nonneg (legField_pos hν h0 h1 hs).le _
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact legEnergy_integrand_le hν h0 h1 hs
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun s => 2 * legField ν σ s ^ (1 / 2 : ℝ))
    (f' := fun s => (legWidth ν σ s ^ (ν - 1) - σ ^ ν * Real.exp (-s)) *
        legField ν σ s ^ (-(1 / 2) : ℝ)) ?_ ?_ hint2 (by simpa using hlim.const_mul 2)
  · rw [hftc, legField_zero h0, Real.zero_rpow (by norm_num)]; simp
  · exact (continuous_const.mul ((continuous_legField_right hν σ).rpow_const
      (fun _ => Or.inr (by norm_num)))).continuousWithinAt
  · intro s hs
    have h2 := ((hasDerivAt_legField_right hν σ s).rpow_const (p := 1 / 2)
      (Or.inl (legField_pos hν h0 h1 hs).ne')).const_mul 2
    convert h2 using 1
    norm_num
    ring

/-- The derivative of `m` is `(ν/2) (1/σ - 1) ℓ`. -/
theorem hasDerivAt_legEnergy {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    HasDerivAt (legEnergy ν) (ν / 2 * (1 / σ - 1) * legLength ν σ) σ := by
  obtain ⟨σ₁, h01, h1σ⟩ := exists_between h0
  obtain ⟨σ₂, hσ2, h21⟩ := exists_between h1
  have hnhds : Ioo σ₁ σ₂ ∈ 𝓝 σ := Ioo_mem_nhds h1σ hσ2
  have hν0 : 0 < ν := by linarith
  set F' : ℝ → ℝ → ℝ := fun x s => (ν * x ^ (ν - 1) * Real.exp (-s) - ν * legWidth ν x s ^ (ν - 1)) *
    (1 / 2) * legField ν x s ^ ((1 / 2 : ℝ) - 1) with hF'
  have hexpo : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x s => legField ν x s ^ (1 / 2 : ℝ)) (F' := F') (x₀ := σ) (s := Ioo σ₁ σ₂)
    (bound := fun s => (σ₁ ^ ν * (1 - σ₂)) ^ (-(1 / 2) : ℝ) * (ν * Real.exp ν * legBound ν s))
    hnhds (Eventually.of_forall fun x => aestronglyMeasurable_legEnergy hν x)
    (integrableOn_legEnergy hν h0 h1) ?_ ?_ (((integrableOn_legBound ν).const_mul _).const_mul _) ?_
  · have h2 := key.2
    have h3 : (∫ s in Ioi (0 : ℝ), F' σ s) = ν / 2 * (1 / σ - 1) * legLength ν σ := by
      obtain ⟨hi1, hi2⟩ := integral_legField_deriv hν h0 h1
      have hint2 : IntegrableOn (fun s => (legWidth ν σ s ^ (ν - 1) - σ ^ ν * Real.exp (-s)) *
          legField ν σ s ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
        refine ((integrableOn_legLength hν h0 h1).sub hi1).congr (Eventually.of_forall fun s => ?_)
        simp only [Pi.sub_apply]
        ring
      have h4 : ∀ s, F' σ s = ν / 2 * (1 / σ - 1) *
          (legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)) -
          ν / 2 * (1 / σ) * ((legWidth ν σ s ^ (ν - 1) - σ ^ ν * Real.exp (-s)) *
            legField ν σ s ^ (-(1 / 2) : ℝ)) := by
        intro s
        have h5 : σ ^ (ν - 1) = σ ^ ν / σ := by rw [Real.rpow_sub_one h0.ne']
        simp only [hF', hexpo, h5]
        field_simp
        ring
      simp_rw [h4]
      rw [integral_sub ((integrableOn_legLength hν h0 h1).const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, hi2, mul_zero, sub_zero]
      rfl
    rw [h3] at h2
    exact h2
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (Continuous.continuousOn ?_) ?_
    · have := (continuous_legWidth_right ν σ).rpow_const (p := ν - 1) (fun _ => Or.inr (by linarith))
      fun_prop
    · exact (continuous_legField_right hν σ).continuousOn.rpow_const
        (fun s hs => Or.inl (legField_pos hν h0 h1 hs).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hs' : 0 < s := hs
    have hx0 := h01.trans hx.1
    have hx1 := hx.2.trans h21
    have hf := legField_pos hν hx0 hx1 hs
    have hw := legWidth_rpow_le hν hx1.le hs'.le
    have hw0 := Real.rpow_nonneg (legWidth_nonneg ν x s) (ν - 1)
    have hxν : x ^ (ν - 1) * Real.exp (-s) ≤ Real.exp ν * Real.exp (-s) := by
      gcongr
      exact (Real.rpow_le_one hx0.le hx1.le (by linarith)).trans (Real.one_le_exp hν0.le)
    have hxν0 : 0 ≤ x ^ (ν - 1) * Real.exp (-s) := by positivity
    have hbound0 : 0 ≤ legBound ν s := by unfold legBound; positivity
    have h6 : |ν * x ^ (ν - 1) * Real.exp (-s) - ν * legWidth ν x s ^ (ν - 1)| ≤
        ν * (Real.exp ν * Real.exp (-s)) := by
      have : ν * x ^ (ν - 1) * Real.exp (-s) - ν * legWidth ν x s ^ (ν - 1) =
        ν * (x ^ (ν - 1) * Real.exp (-s) - legWidth ν x s ^ (ν - 1)) := by ring
      rw [this, abs_mul, abs_of_pos hν0]
      refine mul_le_mul_of_nonneg_left ?_ hν0.le
      rw [abs_le]
      constructor <;> linarith
    simp only [hF', hexpo, norm_mul]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (Real.rpow_nonneg hf.le _)]
    calc |ν * x ^ (ν - 1) * Real.exp (-s) - ν * legWidth ν x s ^ (ν - 1)| * (1 / 2) *
          legField ν x s ^ (-(1 / 2) : ℝ)
        ≤ (ν * (Real.exp ν * Real.exp (-s))) * 1 * ((σ₁ ^ ν * (1 - σ₂)) ^ (-(1 / 2) : ℝ) *
          (Real.exp s * legBound ν s)) := by
          refine mul_le_mul (mul_le_mul h6 (by norm_num) (by norm_num) (by positivity)) ?_
            (Real.rpow_nonneg hf.le _) (by positivity)
          exact (legField_rpow_neg_le hν hx0 hx1 hs').trans
            (mul_le_mul_of_nonneg_right (legFactor_le hν h01 h21 hx) (by positivity))
      _ = (σ₁ ^ ν * (1 - σ₂)) ^ (-(1 / 2) : ℝ) * (ν * Real.exp ν * legBound ν s) *
          (Real.exp (-s) * Real.exp s) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs x hx
    have hx0 := h01.trans hx.1
    have hx1 := hx.2.trans h21
    exact (hasDerivAt_legField_left hν hx0 s).rpow_const (Or.inl (legField_pos hν hx0 hx1 hs).ne')

/-! ## The scaled integral: `ℓ` increases strictly and tends to infinity -/

/-- The function `D_σ(x) = exp (-ν σ x) - [1 - x]_+^ν`. -/
noncomputable def scaledField (ν σ x : ℝ) : ℝ := Real.exp (-(ν * σ * x)) - (max 0 (1 - x)) ^ ν

/-- The integral `g(σ)` of the scaled integrand. -/
noncomputable def scaledLength (ν σ : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (max 0 (1 - x)) ^ (ν - 1) * scaledField ν σ x ^ (-(1 / 2) : ℝ)

theorem legWidth_scaled {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (x : ℝ) :
    legWidth ν σ (ν * σ * x) = σ * max 0 (1 - x) := by
  have hν0 : ν ≠ 0 := by linarith
  have : σ - ν * σ * x / ν = σ * (1 - x) := by field_simp
  rw [legWidth, this, mul_max_of_nonneg _ _ h0.le, mul_zero]

theorem legField_scaled {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (x : ℝ) :
    legField ν σ (ν * σ * x) = σ ^ ν * scaledField ν σ x := by
  rw [legField, legWidth_scaled hν h0, Real.mul_rpow h0.le (le_max_left _ _), scaledField]
  ring

theorem scaledField_pos {ν σ x : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hx : 0 < x) :
    0 < scaledField ν σ x := by
  have hν0 : 0 < ν := by linarith
  have h := legField_pos hν h0 h1 (by positivity : 0 < ν * σ * x)
  rw [legField_scaled hν h0] at h
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos h0 _)).1 h

theorem legIntegrand_scaled {ν σ x : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hx : 0 < x) :
    legWidth ν σ (ν * σ * x) ^ (ν - 1) * legField ν σ (ν * σ * x) ^ (-(1 / 2) : ℝ) =
      σ ^ (ν / 2 - 1) * ((max 0 (1 - x)) ^ (ν - 1) * scaledField ν σ x ^ (-(1 / 2) : ℝ)) := by
  have h2 : σ ^ (ν / 2 - 1) = σ ^ (ν - 1) * (σ ^ ν) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]; congr 1; ring
  rw [legWidth_scaled hν h0, legField_scaled hν h0, Real.mul_rpow h0.le (le_max_left _ _),
    Real.mul_rpow (Real.rpow_nonneg h0.le _) (scaledField_pos hν h0 h1 hx).le, h2]
  ring

theorem integrableOn_scaledLength {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun x => (max 0 (1 - x)) ^ (ν - 1) * scaledField ν σ x ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
  have hνσ : 0 < ν * σ := mul_pos (by linarith) h0
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun s => legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)) 0 hνσ).2
    (by rw [mul_zero]; exact integrableOn_legLength hν h0 h1)
  have h2 : IntegrableOn (fun x => (σ ^ (ν / 2 - 1))⁻¹ * (legWidth ν σ (ν * σ * x) ^ (ν - 1) *
      legField ν σ (ν * σ * x) ^ (-(1 / 2) : ℝ))) (Ioi 0) := h.const_mul _
  refine h2.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have h3 := (Real.rpow_pos_of_pos h0 (ν / 2 - 1)).ne'
  simp only [legIntegrand_scaled hν h0 h1 hx]
  rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]

/-- `ℓ(σ) = ν σ^(ν/2) g(σ)`. -/
theorem legLength_eq_scaled {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) :
    legLength ν σ = ν * σ ^ (ν / 2) * scaledLength ν σ := by
  have hνσ : 0 < ν * σ := mul_pos (by linarith) h0
  have h := integral_comp_mul_left_Ioi'
    (fun s => legWidth ν σ s ^ (ν - 1) * legField ν σ s ^ (-(1 / 2) : ℝ)) 0 hνσ
  rw [mul_zero] at h
  rw [legLength, ← h, setIntegral_congr_fun measurableSet_Ioi
    (fun x hx => legIntegrand_scaled hν h0 h1 hx), integral_const_mul, scaledLength, smul_eq_mul]
  have h2 : σ ^ (ν / 2) = σ ^ (ν / 2 - 1) * σ := by rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  rw [h2]
  ring

theorem scaledLength_mono {ν σ σ' : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h : σ ≤ σ') (h1 : σ' < 1) :
    scaledLength ν σ ≤ scaledLength ν σ' := by
  have hν0 : 0 < ν := by linarith
  refine setIntegral_mono_on (integrableOn_scaledLength hν h0 (h.trans_lt h1))
    (integrableOn_scaledLength hν (h0.trans_le h) h1) measurableSet_Ioi ?_
  intro x hx
  have hx' : 0 < x := hx
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_max_left _ _) _)
  refine Real.rpow_le_rpow_of_nonpos (scaledField_pos hν (h0.trans_le h) h1 hx) ?_ (by norm_num)
  unfold scaledField
  have : Real.exp (-(ν * σ' * x)) ≤ Real.exp (-(ν * σ * x)) := by
    apply Real.exp_le_exp.2
    have : ν * σ * x ≤ ν * σ' * x := by gcongr
    linarith
  linarith

/-- The integral `ℓ` increases strictly. -/
theorem legLength_strictMonoOn {ν : ℝ} (hν : 1 < ν) : StrictMonoOn (legLength ν) (Ioo 0 1) := by
  intro σ hσ σ' hσ' h
  have hν0 : 0 < ν := by linarith
  have h2 := legLength_pos hν hσ.1 hσ.2
  rw [legLength_eq_scaled hν hσ.1 hσ.2] at h2
  have h3 : 0 < scaledLength ν σ :=
    (mul_pos_iff_of_pos_left (mul_pos hν0 (Real.rpow_pos_of_pos hσ.1 _))).1 h2
  rw [legLength_eq_scaled hν hσ.1 hσ.2, legLength_eq_scaled hν hσ'.1 hσ'.2]
  have h4 : σ ^ (ν / 2) < σ' ^ (ν / 2) := Real.rpow_lt_rpow hσ.1.le h (by linarith)
  have h5 := scaledLength_mono hν hσ.1 h.le hσ'.2
  calc ν * σ ^ (ν / 2) * scaledLength ν σ < ν * σ' ^ (ν / 2) * scaledLength ν σ := by gcongr
    _ ≤ ν * σ' ^ (ν / 2) * scaledLength ν σ' := by
        have := Real.rpow_nonneg hσ'.1.le (ν / 2)
        gcongr

/-- Near `x = 0` the function `D_σ` is at most `(ν + ν²) x²` for `x ≥ 1 - σ`. -/
theorem scaledField_le {ν σ x : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1) (hx0 : 0 < x)
    (hx : 1 - σ ≤ x) (hx1 : x ≤ 1 / (2 * ν)) : scaledField ν σ x ≤ (ν + ν ^ 2) * x ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hνx : ν * x ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hx1 hν0.le
    have h2 : ν * (1 / (2 * ν)) = 1 / 2 := by field_simp
    linarith
  have hx2 : x ≤ 1 := by nlinarith
  have h2 : 1 + ν * (-x) ≤ (1 + (-x)) ^ ν := one_add_mul_self_le_rpow_one_add (by linarith) hν.le
  have h3 : (max 0 (1 - x)) = 1 + -x := by rw [max_eq_right (by linarith)]; ring
  have hy0 : 0 ≤ ν * σ * x := by positivity
  have hy1 : ν * σ * x ≤ ν * x := by nlinarith [mul_pos hν0 hx0]
  have h4 := Real.abs_exp_sub_one_sub_id_le (x := -(ν * σ * x)) (by
    rw [abs_neg, abs_of_nonneg hy0]; linarith)
  have h5 := (abs_le.1 h4).2
  have h6 : (-(ν * σ * x)) ^ 2 ≤ (ν * x) ^ 2 := by
    rw [neg_sq]; exact pow_le_pow_left₀ hy0 hy1 2
  rw [scaledField, h3]
  nlinarith [mul_nonneg hν0.le (mul_nonneg hx0.le (sub_nonneg.2 hx))]

/-- The lower bound of `g` by a logarithm. -/
theorem scaledLength_ge {ν σ : ℝ} (hν : 1 < ν) (h0 : 0 < σ) (h1 : σ < 1)
    (h2 : 1 - σ ≤ 1 / (2 * ν)) :
    (1 / 2 : ℝ) ^ (ν - 1) * (ν + ν ^ 2) ^ (-(1 / 2) : ℝ) * Real.log (1 / (2 * ν) / (1 - σ)) ≤
      scaledLength ν σ := by
  have hν0 : 0 < ν := by linarith
  have hδ : 0 < 1 - σ := by linarith
  have hx₀ : 0 < 1 / (2 * ν) := by positivity
  set C : ℝ := (1 / 2 : ℝ) ^ (ν - 1) * (ν + ν ^ 2) ^ (-(1 / 2) : ℝ) with hC
  have hsub : Ioc (1 - σ) (1 / (2 * ν)) ⊆ Ioi 0 := fun x hx => hδ.trans hx.1
  have hint := integrableOn_scaledLength hν h0 h1
  have hinv : IntervalIntegrable (fun x : ℝ => C * x⁻¹) volume (1 - σ) (1 / (2 * ν)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h2]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hδ.trans_le hx.1).ne')
  calc C * Real.log (1 / (2 * ν) / (1 - σ)) = ∫ x in (1 - σ)..(1 / (2 * ν)), C * x⁻¹ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ hx₀]
    _ = ∫ x in Ioc (1 - σ) (1 / (2 * ν)), C * x⁻¹ := intervalIntegral.integral_of_le h2
    _ ≤ ∫ x in Ioc (1 - σ) (1 / (2 * ν)),
          (max 0 (1 - x)) ^ (ν - 1) * scaledField ν σ x ^ (-(1 / 2) : ℝ) := by
        refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2).1 hinv)
          (hint.mono_set hsub) measurableSet_Ioc ?_
        intro x hx
        have hx0 : 0 < x := hsub hx
        have hx1 : x ≤ 1 / 2 := hx.2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
        have h3 : (1 / 2 : ℝ) ^ (ν - 1) ≤ (max 0 (1 - x)) ^ (ν - 1) :=
          Real.rpow_le_rpow (by norm_num) ((by linarith : 1 / 2 ≤ 1 - x).trans (le_max_right _ _))
            (by linarith)
        have h4 : (ν + ν ^ 2) ^ (-(1 / 2) : ℝ) * x⁻¹ ≤ scaledField ν σ x ^ (-(1 / 2) : ℝ) := by
          have h5 := Real.rpow_le_rpow_of_nonpos (scaledField_pos hν h0 h1 hx0)
            (scaledField_le hν h0 h1 hx0 hx.1.le hx.2) (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
          refine le_of_eq_of_le ?_ h5
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast x 2,
            ← Real.rpow_mul hx0.le]
          norm_num
          exact Or.inl (Real.rpow_neg_one x).symm
        calc C * x⁻¹ = (1 / 2 : ℝ) ^ (ν - 1) * ((ν + ν ^ 2) ^ (-(1 / 2) : ℝ) * x⁻¹) := by rw [hC]; ring
          _ ≤ _ := mul_le_mul h3 h4 (by positivity) (Real.rpow_nonneg (le_max_left _ _) _)
    _ ≤ scaledLength ν σ := by
        refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _)
          (Real.rpow_nonneg (scaledField_pos hν h0 h1 hx).le _)

/-- The integral `ℓ(σ)` tends to infinity for `σ → 1`. -/
theorem tendsto_legLength {ν : ℝ} (hν : 1 < ν) : Tendsto (legLength ν) (𝓝[<] 1) atTop := by
  have hν0 : 0 < ν := by linarith
  have hx₀ : 0 < 1 / (2 * ν) := by positivity
  set C : ℝ := (1 / 2 : ℝ) ^ (ν - 1) * (ν + ν ^ 2) ^ (-(1 / 2) : ℝ) with hC
  have hC0 : 0 < C := by positivity
  have h1 : Tendsto (fun σ : ℝ => 1 - σ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ => 1 - σ) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ' : σ < 1 := hσ
      exact mem_Ioi.2 (by linarith)
  have h2 : Tendsto (fun σ : ℝ => Real.log (1 / (2 * ν) / (1 - σ))) (𝓝[<] 1) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    simp_rw [div_eq_mul_inv (1 / (2 * ν))]
    exact (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hx₀
  have h3 : Tendsto (fun σ : ℝ => ν * (1 / 2 : ℝ) ^ (ν / 2) *
      (C * Real.log (1 / (2 * ν) / (1 - σ)))) (𝓝[<] 1) atTop :=
    (h2.const_mul_atTop hC0).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h3
  have h4 : max (1 / 2) (1 - 1 / (2 * ν)) < 1 := max_lt (by norm_num) (by linarith)
  filter_upwards [Ioo_mem_nhdsLT h4] with σ hσ
  have h5 : 1 / 2 < σ := (le_max_left _ _).trans_lt hσ.1
  have h6 : 1 - 1 / (2 * ν) < σ := (le_max_right _ _).trans_lt hσ.1
  have h0 : 0 < σ := by linarith
  have h7 := scaledLength_ge hν h0 hσ.2 (by linarith)
  have h8 : 0 ≤ scaledLength ν σ := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    exact mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _)
      (Real.rpow_nonneg (scaledField_pos hν h0 hσ.2 hx).le _)
  rw [legLength_eq_scaled hν h0 hσ.2]
  calc ν * (1 / 2 : ℝ) ^ (ν / 2) * (C * Real.log (1 / (2 * ν) / (1 - σ)))
      ≤ ν * (1 / 2 : ℝ) ^ (ν / 2) * scaledLength ν σ := by gcongr
    _ ≤ ν * σ ^ (ν / 2) * scaledLength ν σ := by gcongr

/-! ## The functions of Proposition 7 in the variable `σ` -/

/-- The number `c = c_* + (1 + b) (σ - 1 - log σ)`. -/
noncomputable def paramC (γ b σ : ℝ) : ℝ := drainThreshold γ b + (1 + b) * (σ - 1 - Real.log σ)

/-- The height `Z₁ = log (1 + b) - ν log ((1 + b) σ)`. -/
noncomputable def paramZ (γ b σ : ℝ) : ℝ :=
  Real.log (1 + b) - γ / (γ - 1) * (Real.log (1 + b) + Real.log σ)

theorem one_lt_nu {γ : ℝ} (hγ : 1 < γ) : 1 < γ / (γ - 1) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem drainPressure_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (s : ℝ) :
    drainPressure γ b (paramC γ b σ) (paramZ γ b σ + s) =
      (1 + b) ^ (γ / (γ - 1)) * legWidth (γ / (γ - 1)) σ s ^ (γ / (γ - 1)) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hB : 0 < 1 + b := by linarith
  have h : 1 + paramC γ b σ - (γ - 1) / γ * (1 + b) * (paramZ γ b σ + s) =
      (1 + b) * (σ - s / (γ / (γ - 1))) := by
    unfold paramC paramZ drainThreshold
    field_simp
    ring
  rw [drainPressure, h, ← mul_zero (1 + b), ← mul_max_of_nonneg _ _ hB.le,
    Real.mul_rpow hB.le (le_max_left _ _)]
  rfl

theorem drainField_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (s : ℝ) :
    drainField γ b (paramC γ b σ) (paramZ γ b σ + s) =
      (1 + b) ^ (γ / (γ - 1)) * legField (γ / (γ - 1)) σ s := by
  have hB : 0 < 1 + b := by linarith
  have h : (1 + b) * Real.exp (-(paramZ γ b σ + s)) =
      (1 + b) ^ (γ / (γ - 1)) * (σ ^ (γ / (γ - 1)) * Real.exp (-s)) := by
    rw [Real.rpow_def_of_pos hB, Real.rpow_def_of_pos h0, ← Real.exp_add, ← Real.exp_add]
    nth_rewrite 1 [← Real.exp_log hB]
    rw [← Real.exp_add]
    congr 1
    unfold paramZ
    ring
  rw [drainField, drainPressure_param hγ hb, h, legField]
  ring

theorem drainField_param' {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (Z : ℝ) :
    drainField γ b (paramC γ b σ) Z =
      (1 + b) ^ (γ / (γ - 1)) * legField (γ / (γ - 1)) σ (Z - paramZ γ b σ) := by
  rw [← drainField_param hγ hb h0]; congr 1; ring

theorem drainField_pos_param {γ b σ Z : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1)
    (hZ : paramZ γ b σ < Z) : 0 < drainField γ b (paramC γ b σ) Z := by
  rw [drainField_param' hγ hb h0]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (legField_pos (one_lt_nu hγ) h0 h1 (by linarith))

theorem isGreatest_paramZ {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    IsGreatest {Z | drainField γ b (paramC γ b σ) Z = 0} (paramZ γ b σ) := by
  constructor
  · change drainField γ b (paramC γ b σ) (paramZ γ b σ) = 0
    rw [drainField_param' hγ hb h0, sub_self, legField_zero h0, mul_zero]
  · intro Z hZ
    by_contra hn
    exact (drainField_pos_param hγ hb h0 h1 (not_le.1 hn)).ne' hZ

theorem drainFoot_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    drainFoot γ b (paramC γ b σ) = paramZ γ b σ :=
  (isGreatest_paramZ hγ hb h0 h1).csSup_eq

/-- The shift of an integral over a half line. -/
theorem setIntegral_Ioi_shift (f : ℝ → ℝ) (Z : ℝ) :
    ∫ x in Ioi Z, f x = ∫ s in Ioi (0 : ℝ), f (Z + s) := by
  have h := (measurePreserving_add_left volume Z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft Z) f (Ioi Z)
  rw [← h]
  simp

theorem integrableOn_Ioi_shift {f : ℝ → ℝ} {Z : ℝ}
    (h : IntegrableOn (fun s => f (Z + s)) (Ioi (0 : ℝ))) : IntegrableOn f (Ioi Z) := by
  rw [← (measurePreserving_add_left volume Z).integrableOn_comp_preimage
    (measurableEmbedding_addLeft Z)]
  have : (fun x => Z + x) ⁻¹' Ioi Z = Ioi (0 : ℝ) := by ext x; simp
  rw [this]
  exact h

theorem length_integrand_param {γ b σ s : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1)
    (hs : 0 < s) :
    drainPressure γ b (paramC γ b σ) (paramZ γ b σ + s) ^ (1 / γ) *
        drainField γ b (paramC γ b σ) (paramZ γ b σ + s) ^ (-(1 / 2) : ℝ) =
      (1 + b) ^ (γ / (γ - 1) / 2 - 1) * (legWidth (γ / (γ - 1)) σ s ^ (γ / (γ - 1) - 1) *
        legField (γ / (γ - 1)) σ s ^ (-(1 / 2) : ℝ)) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hB : 0 < 1 + b := by linarith
  have hw := legWidth_nonneg (γ / (γ - 1)) σ s
  have hexp : γ / (γ - 1) * (1 / γ) = γ / (γ - 1) - 1 := by field_simp; ring
  rw [drainPressure_param hγ hb, drainField_param hγ hb h0,
    Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hw _),
    Real.mul_rpow (Real.rpow_nonneg hB.le _) (legField_pos (one_lt_nu hγ) h0 h1 hs).le,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hw, ← Real.rpow_mul hB.le, hexp]
  have h2 : (1 + b) ^ (γ / (γ - 1) / 2 - 1) =
      (1 + b) ^ (γ / (γ - 1) - 1) * (1 + b) ^ (γ / (γ - 1) * -(1 / 2)) := by
    rw [← Real.rpow_add hB]; congr 1; ring
  rw [h2]
  ring

theorem energy_integrand_param {γ b σ s : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1)
    (hs : 0 < s) :
    drainField γ b (paramC γ b σ) (paramZ γ b σ + s) ^ (1 / 2 : ℝ) =
      (1 + b) ^ (γ / (γ - 1) / 2 - 1) * ((1 + b) * legField (γ / (γ - 1)) σ s ^ (1 / 2 : ℝ)) := by
  have hB : 0 < 1 + b := by linarith
  rw [drainField_param hγ hb h0,
    Real.mul_rpow (Real.rpow_nonneg hB.le _) (legField_pos (one_lt_nu hγ) h0 h1 hs).le,
    ← Real.rpow_mul hB.le, ← mul_assoc, ← Real.rpow_add_one hB.ne']
  congr 2
  ring

theorem integrableOn_length_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun Z => drainPressure γ b (paramC γ b σ) Z ^ (1 / γ) *
      drainField γ b (paramC γ b σ) Z ^ (-(1 / 2) : ℝ)) (Ioi (paramZ γ b σ)) := by
  refine integrableOn_Ioi_shift ?_
  have h : IntegrableOn (fun s => (1 + b) ^ (γ / (γ - 1) / 2 - 1) *
      (legWidth (γ / (γ - 1)) σ s ^ (γ / (γ - 1) - 1) *
        legField (γ / (γ - 1)) σ s ^ (-(1 / 2) : ℝ))) (Ioi 0) :=
    (integrableOn_legLength (one_lt_nu hγ) h0 h1).const_mul _
  exact h.congr_fun (fun s hs => (length_integrand_param hγ hb h0 h1 hs).symm) measurableSet_Ioi

theorem integrableOn_energy_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun Z => drainField γ b (paramC γ b σ) Z ^ (1 / 2 : ℝ)) (Ioi (paramZ γ b σ)) := by
  refine integrableOn_Ioi_shift ?_
  have h : IntegrableOn (fun s => (1 + b) ^ (γ / (γ - 1) / 2 - 1) *
      ((1 + b) * legField (γ / (γ - 1)) σ s ^ (1 / 2 : ℝ))) (Ioi 0) :=
    ((integrableOn_legEnergy (one_lt_nu hγ) h0 h1).const_mul _).const_mul _
  exact h.congr_fun (fun s hs => (energy_integrand_param hγ hb h0 h1 hs).symm) measurableSet_Ioi

/-- The common factor `2 √b (1 + b)^(ν/2 - 1)`. -/
noncomputable def paramFactor (γ b : ℝ) : ℝ := 2 * √b * (1 + b) ^ (γ / (γ - 1) / 2 - 1)

theorem paramFactor_pos {γ b : ℝ} (hb : 0 < b) : 0 < paramFactor γ b := by
  have : 0 < 1 + b := by linarith
  unfold paramFactor
  positivity

/-- The length in the variable `σ`. -/
theorem drainLength_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    drainLength γ b (paramC γ b σ) = paramFactor γ b * legLength (γ / (γ - 1)) σ := by
  rw [drainLength, drainFoot_param hγ hb h0 h1, setIntegral_Ioi_shift,
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => length_integrand_param hγ hb h0 h1 hs),
    integral_const_mul, paramFactor, legLength]
  ring

/-- The energy in the variable `σ`, without the common factor. -/
noncomputable def paramEnergy (γ b σ : ℝ) : ℝ :=
  (γ / (γ - 1) * paramC γ b σ - 2 * b) * legLength (γ / (γ - 1)) σ +
    2 * (1 + b) * legEnergy (γ / (γ - 1)) σ

theorem drainEnergy_param {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    drainEnergy γ b (paramC γ b σ) = paramFactor γ b * paramEnergy γ b σ := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hc : paramC γ b σ / ((γ - 1) / γ) = γ / (γ - 1) * paramC γ b σ := by field_simp
  rw [drainEnergy, drainLength_param hγ hb h0 h1, drainFoot_param hγ hb h0 h1, setIntegral_Ioi_shift,
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => energy_integrand_param hγ hb h0 h1 hs),
    integral_const_mul, integral_const_mul, hc, paramEnergy, paramFactor, legEnergy]
  ring

/-- The number `c` decreases strictly with `σ`. -/
theorem paramC_strictAntiOn {γ b : ℝ} (hb : 0 < b) : StrictAntiOn (paramC γ b) (Ioo 0 1) := by
  intro σ hσ σ' hσ' h
  have hσ0 : 0 < σ := hσ.1
  have hσ'0 : 0 < σ' := hσ'.1
  have h2 : Real.log (σ / σ') < σ / σ' - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (by rw [Ne, div_eq_one_iff_eq hσ'0.ne']; exact h.ne)
  rw [Real.log_div hσ0.ne' hσ'0.ne'] at h2
  have h3 : σ / σ' - 1 < σ - σ' := by
    rw [div_sub_one hσ'0.ne', div_lt_iff₀ hσ'0]
    nlinarith [hσ'.2]
  unfold paramC
  have h4 : σ' - 1 - Real.log σ' < σ - 1 - Real.log σ := by linarith
  have := mul_lt_mul_of_pos_left h4 (by linarith : 0 < 1 + b)
  linarith

theorem continuousOn_paramC (γ b : ℝ) : ContinuousOn (paramC γ b) (Ioi 0) := by
  unfold paramC
  refine continuousOn_const.add (continuousOn_const.mul ?_)
  exact (continuousOn_id.sub continuousOn_const).sub
    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)

theorem paramC_one (γ b : ℝ) : paramC γ b 1 = drainThreshold γ b := by simp [paramC]

/-- Every `c > c_*` belongs to a number `σ` in `(0, 1)`. -/
theorem exists_param {γ b c : ℝ} (hb : 0 < b) (hc : drainThreshold γ b < c) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, paramC γ b σ = c := by
  have hB : 0 < 1 + b := by linarith
  set t : ℝ := (c - drainThreshold γ b) / (1 + b) with ht
  have ht0 : 0 < t := div_pos (by linarith) hB
  set σ₀ : ℝ := Real.exp (-(1 + t)) with hσ₀
  have hσ0 : 0 < σ₀ := Real.exp_pos _
  have hσ1 : σ₀ < 1 := (Real.exp_lt_exp.2 (by linarith : -(1 + t) < 0)).trans_eq Real.exp_zero
  have h1 : c < paramC γ b σ₀ := by
    have h2 : paramC γ b σ₀ = drainThreshold γ b + (1 + b) * (σ₀ + t) := by
      rw [paramC, hσ₀, Real.log_exp]; ring
    have h3 : (1 + b) * t = c - drainThreshold γ b := by rw [ht]; field_simp
    have h4 := mul_pos hB hσ0
    rw [h2]
    nlinarith
  have hmem : c ∈ Ioo (paramC γ b 1) (paramC γ b σ₀) := ⟨by rw [paramC_one]; exact hc, h1⟩
  obtain ⟨σ, hσ, hσc⟩ := intermediate_value_Ioo' hσ1.le
    ((continuousOn_paramC γ b).mono fun x hx => hσ0.trans_le hx.1) hmem
  exact ⟨σ, ⟨hσ0.trans hσ.1, hσ.2⟩, hσc⟩

theorem drainThreshold_lt_paramC {γ b σ : ℝ} (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1) :
    drainThreshold γ b < paramC γ b σ := by
  have h2 := Real.log_lt_sub_one_of_pos h0 h1.ne
  have := mul_pos (by linarith : 0 < 1 + b) (by linarith : 0 < σ - 1 - Real.log σ)
  unfold paramC
  linarith

/-- The energy decreases strictly with `σ` as long as `c ≤ 2 b/ν`. -/
theorem paramEnergy_lt {γ b σ σ' : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ') (h : σ' < σ) (h1 : σ < 1)
    (hc : γ / (γ - 1) * paramC γ b σ' ≤ 2 * b) : paramEnergy γ b σ < paramEnergy γ b σ' := by
  have hν := one_lt_nu hγ
  set ν : ℝ := γ / (γ - 1) with hνdef
  have hν0 : 0 < ν := by linarith
  have hB : 0 < 1 + b := by linarith
  have hC : ∀ x ∈ Icc σ' σ, HasDerivAt (paramC γ b) ((1 + b) * (1 - x⁻¹)) x := by
    intro x hx
    have hx0 : 0 < x := h0.trans_le hx.1
    exact ((((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx0.ne')).const_mul _).const_add _
  have hM : ∀ x ∈ Icc σ' σ, HasDerivAt (legEnergy ν) (ν / 2 * (1 / x - 1) * legLength ν x) x :=
    fun x hx => hasDerivAt_legEnergy hν (h0.trans_le hx.1) (hx.2.trans_lt h1)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (legEnergy ν)
    (fun x => ν / 2 * (1 / x - 1) * legLength ν x) h
    (fun x hx => (hM x hx).continuousAt.continuousWithinAt)
    (fun x hx => hM x (Ioo_subset_Icc_self hx)) (paramC γ b) (fun x => (1 + b) * (1 - x⁻¹))
    (fun x hx => (hC x hx).continuousAt.continuousWithinAt)
    (fun x hx => hC x (Ioo_subset_Icc_self hx))
  have hξ0 : 0 < ξ := h0.trans hξ.1
  have hξ1 : ξ < 1 := hξ.2.trans h1
  have hfac : 0 < ξ⁻¹ - 1 := by
    have := (one_lt_inv₀ hξ0).2 hξ1
    linarith
  have hkey : 2 * (1 + b) * (legEnergy ν σ - legEnergy ν σ') =
      ν * (paramC γ b σ' - paramC γ b σ) * legLength ν ξ := by
    have h3 : (ξ⁻¹ - 1) * (2 * (1 + b) * (legEnergy ν σ - legEnergy ν σ')) =
        (ξ⁻¹ - 1) * (ν * (paramC γ b σ' - paramC γ b σ) * legLength ν ξ) := by
      simp only [one_div] at hξeq
      linear_combination 2 * hξeq
    exact mul_left_cancel₀ hfac.ne' h3
  have hanti : paramC γ b σ < paramC γ b σ' :=
    paramC_strictAntiOn hb ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h
  have hl1 : legLength ν σ' < legLength ν ξ :=
    legLength_strictMonoOn hν ⟨h0, h.trans h1⟩ ⟨hξ0, hξ1⟩ hξ.1
  have hl2 : legLength ν ξ < legLength ν σ :=
    legLength_strictMonoOn hν ⟨hξ0, hξ1⟩ ⟨h0.trans h, h1⟩ hξ.2
  have hc2 : ν * paramC γ b σ < 2 * b := (mul_lt_mul_of_pos_left hanti hν0).trans_le hc
  have h5 := mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hl1.le)
  have h6 := mul_pos (sub_pos.2 hc2) (sub_pos.2 hl2)
  have h7 : paramEnergy γ b σ' - paramEnergy γ b σ =
      (2 * b - ν * paramC γ b σ') * (legLength ν ξ - legLength ν σ') +
        (2 * b - ν * paramC γ b σ) * (legLength ν σ - legLength ν ξ) := by
    simp only [paramEnergy, ← hνdef]
    linear_combination (-1) * hkey
  linarith

theorem paramEnergy_pos {γ b σ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (h0 : 0 < σ) (h1 : σ < 1)
    (hc : 2 * b ≤ γ / (γ - 1) * paramC γ b σ) : 0 < paramEnergy γ b σ := by
  have hν := one_lt_nu hγ
  have h2 := legLength_pos hν h0 h1
  have h3 := legEnergy_pos hν h0 h1
  have h4 := mul_nonneg (sub_nonneg.2 hc) h2.le
  have h5 : 0 < 2 * (1 + b) * legEnergy (γ / (γ - 1)) σ := by positivity
  unfold paramEnergy
  linarith

theorem continuousAt_paramEnergy {γ b σ : ℝ} (hγ : 1 < γ) (h0 : 0 < σ) (h1 : σ < 1) :
    ContinuousAt (paramEnergy γ b) σ := by
  have hν := one_lt_nu hγ
  have h2 : ContinuousAt (paramC γ b) σ := (continuousOn_paramC γ b).continuousAt (Ioi_mem_nhds h0)
  unfold paramEnergy
  exact (((continuousAt_const.mul h2).sub continuousAt_const).mul (continuousAt_legLength hν h0 h1)).add
    (continuousAt_const.mul (hasDerivAt_legEnergy hν h0 h1).continuousAt)

/-- The number `c_*` is less than `2 b/ν`. -/
theorem nu_mul_drainThreshold_lt {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b) :
    γ / (γ - 1) * drainThreshold γ b < 2 * b := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hB : 0 < 1 + b := by linarith
  have h1 : b ≤ (1 + b) * Real.log (1 + b) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hB) hB.le
    have h3 : (1 + b) * (1 - (1 + b)⁻¹) = b := by field_simp; ring
    linarith
  have h2 : γ / (γ - 1) * drainThreshold γ b = (γ * b - (1 + b) * Real.log (1 + b)) / (γ - 1) := by
    unfold drainThreshold
    field_simp
  rw [h2, div_lt_iff₀ hγ1]
  nlinarith

/-- The energy tends to `-∞` for `σ → 1`. -/
theorem tendsto_paramEnergy {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b) :
    Tendsto (paramEnergy γ b) (𝓝[<] 1) atBot := by
  have hν := one_lt_nu hγ
  have h1 : Tendsto (fun σ => γ / (γ - 1) * paramC γ b σ - 2 * b) (𝓝[<] 1)
      (𝓝 (γ / (γ - 1) * drainThreshold γ b - 2 * b)) := by
    have h2 : ContinuousAt (paramC γ b) 1 := (continuousOn_paramC γ b).continuousAt (Ioi_mem_nhds one_pos)
    have h3 : Tendsto (paramC γ b) (𝓝[<] 1) (𝓝 (drainThreshold γ b)) := by
      rw [← paramC_one γ b]; exact h2.tendsto.mono_left nhdsWithin_le_nhds
    exact (h3.const_mul _).sub_const _
  have h4 := h1.neg_mul_atTop (by linarith [nu_mul_drainThreshold_lt hγ hb]) (tendsto_legLength hν)
  have h5 : Tendsto (fun σ => (γ / (γ - 1) * paramC γ b σ - 2 * b) * legLength (γ / (γ - 1)) σ +
      2 * (1 + b) * 2) (𝓝[<] 1) atBot := tendsto_atBot_add_const_right _ _ h4
  refine tendsto_atBot_mono' _ ?_ h5
  filter_upwards [Ioo_mem_nhdsLT one_pos] with σ hσ
  have h6 := legEnergy_le hν hσ.1 hσ.2
  unfold paramEnergy
  gcongr

end DrainFunctions

open DrainFunctions

/-- **Proposition 7**, the functions, for `γ > 1` and `b > 0`. For `c > c_*` the number `drainFoot` is the largest zero of the
function `β`, `β` is positive above it, and the two integrals of equation (16) converge. The length `𝓛(c)` decreases
strictly with `c`, from infinity at `c_*`, and `F(c)` has exactly one zero. -/
theorem drain_functions {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b) :
    (∀ c > drainThreshold γ b, IsGreatest {Z | drainField γ b c Z = 0} (drainFoot γ b c) ∧
      (∀ Z > drainFoot γ b c, 0 < drainField γ b c Z) ∧
      IntegrableOn (fun Z => drainPressure γ b c Z ^ (1 / γ) * drainField γ b c Z ^ (-(1 / 2) : ℝ))
        (Ioi (drainFoot γ b c)) ∧
      IntegrableOn (fun Z => drainField γ b c Z ^ (1 / 2 : ℝ)) (Ioi (drainFoot γ b c))) ∧
    StrictAntiOn (drainLength γ b) (Ioi (drainThreshold γ b)) ∧
    Tendsto (drainLength γ b) (𝓝[>] (drainThreshold γ b)) atTop ∧
    ∃! c, drainThreshold γ b < c ∧ drainEnergy γ b c = 0 := by
  have hν := one_lt_nu hγ
  have hA := paramFactor_pos (γ := γ) hb
  have hanti : StrictAntiOn (drainLength γ b) (Ioi (drainThreshold γ b)) := by
    intro c hc c' hc' h
    obtain ⟨σ, hσ, rfl⟩ := exists_param hb hc
    obtain ⟨σ', hσ', rfl⟩ := exists_param hb hc'
    have h2 : σ' < σ := ((paramC_strictAntiOn hb).lt_iff_gt hσ hσ').1 h
    rw [drainLength_param hγ hb hσ.1 hσ.2, drainLength_param hγ hb hσ'.1 hσ'.2]
    exact mul_lt_mul_of_pos_left (legLength_strictMonoOn hν hσ' hσ h2) hA
  refine ⟨?_, hanti, ?_, ?_⟩
  · intro c hc
    obtain ⟨σ, hσ, rfl⟩ := exists_param hb hc
    rw [drainFoot_param hγ hb hσ.1 hσ.2]
    exact ⟨isGreatest_paramZ hγ hb hσ.1 hσ.2, fun Z hZ => drainField_pos_param hγ hb hσ.1 hσ.2 hZ,
      integrableOn_length_param hγ hb hσ.1 hσ.2, integrableOn_energy_param hγ hb hσ.1 hσ.2⟩
  · refine tendsto_atTop.2 fun K => ?_
    obtain ⟨σ, hσK, hσ⟩ := (((tendsto_legLength hν).eventually_ge_atTop (K / paramFactor γ b)).and
      (Ioo_mem_nhdsLT one_pos)).exists
    have hσc := drainThreshold_lt_paramC (γ := γ) hb hσ.1 hσ.2
    filter_upwards [Ioo_mem_nhdsGT hσc] with c hc
    refine le_trans ?_ (hanti hc.1 hσc hc.2).le
    rw [drainLength_param hγ hb hσ.1 hσ.2]
    rw [div_le_iff₀ hA] at hσK
    linarith
  · have hzero : ∀ σ ∈ Ioo (0 : ℝ) 1, drainEnergy γ b (paramC γ b σ) = 0 → paramEnergy γ b σ = 0 := by
      intro σ hσ h
      rw [drainEnergy_param hγ hb hσ.1 hσ.2] at h
      exact (mul_eq_zero.1 h).resolve_left hA.ne'
    have hsmall : ∀ σ ∈ Ioo (0 : ℝ) 1, paramEnergy γ b σ = 0 → γ / (γ - 1) * paramC γ b σ ≤ 2 * b := by
      intro σ hσ h
      by_contra hn
      exact (paramEnergy_pos hγ hb hσ.1 hσ.2 (not_le.1 hn).le).ne' h
    obtain ⟨σ₁, hσ₁, hcσ₁⟩ := exists_param (γ := γ) hb
      (lt_max_of_lt_right (lt_add_one (drainThreshold γ b)) :
        drainThreshold γ b < max (2 * b / (γ / (γ - 1))) (drainThreshold γ b + 1))
    have hpos : 0 < paramEnergy γ b σ₁ := by
      refine paramEnergy_pos hγ hb hσ₁.1 hσ₁.2 ?_
      rw [hcσ₁, ← div_le_iff₀' (by linarith : 0 < γ / (γ - 1))]
      exact le_max_left _ _
    obtain ⟨σ₂, hneg, hσ₂⟩ := (((tendsto_paramEnergy hγ hb).eventually_lt_atBot 0).and
      (Ioo_mem_nhdsLT hσ₁.2)).exists
    obtain ⟨σ₀, hσ₀, hσ₀z⟩ := intermediate_value_Icc' hσ₂.1.le (f := paramEnergy γ b)
      (fun x hx => (continuousAt_paramEnergy hγ (hσ₁.1.trans_le hx.1)
        (hx.2.trans_lt hσ₂.2)).continuousWithinAt) ⟨hneg.le, hpos.le⟩
    have hσ₀' : σ₀ ∈ Ioo (0 : ℝ) 1 := ⟨hσ₁.1.trans_le hσ₀.1, hσ₀.2.trans_lt hσ₂.2⟩
    refine ⟨paramC γ b σ₀, ⟨drainThreshold_lt_paramC hb hσ₀'.1 hσ₀'.2, ?_⟩, ?_⟩
    · rw [drainEnergy_param hγ hb hσ₀'.1 hσ₀'.2, hσ₀z, mul_zero]
    · rintro c ⟨hc, hcz⟩
      obtain ⟨σ, hσ, rfl⟩ := exists_param hb hc
      have hσz := hzero σ hσ hcz
      rcases lt_trichotomy σ σ₀ with h | h | h
      · have := paramEnergy_lt hγ hb hσ.1 h hσ₀'.2 (hsmall σ hσ hσz)
        linarith
      · rw [h]
      · have := paramEnergy_lt hγ hb hσ₀'.1 h hσ.2 (hsmall σ₀ hσ₀' hσ₀z)
        linarith

/-- The number `Z₁` lies above the minimum of the function `C(Z)`, `Z₁ > -log (1 + b)/(γ - 1)`, and below the height where the
pressure `p_c` vanishes. -/
theorem drainFoot_mem {γ b c : ℝ} (hγ : 1 < γ) (hb : 0 < b) (hc : drainThreshold γ b < c) :
    -(Real.log (1 + b) / (γ - 1)) < drainFoot γ b c ∧
      drainFoot γ b c < (1 + c) / ((γ - 1) / γ * (1 + b)) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hB : 0 < 1 + b := by linarith
  obtain ⟨σ, hσ, rfl⟩ := exists_param hb hc
  have hσ0 : 0 < σ := hσ.1
  rw [drainFoot_param hγ hb hσ.1 hσ.2]
  constructor
  · have h1 : paramZ γ b σ = -(Real.log (1 + b) / (γ - 1)) + γ / (γ - 1) * -Real.log σ := by
      unfold paramZ
      field_simp
      ring
    have h2 : 0 < γ / (γ - 1) * -Real.log σ :=
      mul_pos (div_pos hγ0 hγ1) (neg_pos.2 (Real.log_neg hσ.1 hσ.2))
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    have h1 : 1 + paramC γ b σ - paramZ γ b σ * ((γ - 1) / γ * (1 + b)) = (1 + b) * σ := by
      unfold paramC paramZ drainThreshold
      field_simp
      ring
    have := mul_pos hB hσ0
    linarith

/-- Every length above `L_* = 𝓛(c₀)` is the length `𝓛(c)` for a number `c` with negative energy. -/
theorem exists_drain {γ b c₀ L : ℝ} (hγ : 1 < γ) (hb : 0 < b) (hc : drainThreshold γ b < c₀)
    (h0 : drainEnergy γ b c₀ = 0) (hL : drainLength γ b c₀ < L) :
    ∃ c > drainThreshold γ b, drainLength γ b c = L ∧ drainEnergy γ b c < 0 := by
  have hν := one_lt_nu hγ
  have hA := paramFactor_pos (γ := γ) hb
  obtain ⟨σ₀, hσ₀, rfl⟩ := exists_param hb hc
  rw [drainEnergy_param hγ hb hσ₀.1 hσ₀.2] at h0
  have hz : paramEnergy γ b σ₀ = 0 := (mul_eq_zero.1 h0).resolve_left hA.ne'
  rw [drainLength_param hγ hb hσ₀.1 hσ₀.2] at hL
  have hsmall : γ / (γ - 1) * paramC γ b σ₀ ≤ 2 * b := by
    by_contra hn
    exact (paramEnergy_pos hγ hb hσ₀.1 hσ₀.2 (not_le.1 hn).le).ne' hz
  obtain ⟨σ₁, hσ₁L, hσ₁⟩ := (((tendsto_legLength hν).eventually_gt_atTop (L / paramFactor γ b)).and
    (Ioo_mem_nhdsLT hσ₀.2)).exists
  rw [div_lt_iff₀' hA] at hσ₁L
  obtain ⟨σ, hσ, hσL⟩ := intermediate_value_Ioo hσ₁.1.le
    (f := fun x => paramFactor γ b * legLength (γ / (γ - 1)) x)
    (fun x hx => (continuousAt_const.mul (continuousAt_legLength hν (hσ₀.1.trans_le hx.1)
      (hx.2.trans_lt hσ₁.2))).continuousWithinAt) ⟨hL, hσ₁L⟩
  have hσ0 : 0 < σ := hσ₀.1.trans hσ.1
  have hσ1 : σ < 1 := hσ.2.trans hσ₁.2
  refine ⟨paramC γ b σ, drainThreshold_lt_paramC hb hσ0 hσ1, ?_, ?_⟩
  · rw [drainLength_param hγ hb hσ0 hσ1]; exact hσL
  · rw [drainEnergy_param hγ hb hσ0 hσ1]
    have := paramEnergy_lt hγ hb hσ₀.1 hσ.1 hσ1 hsmall
    rw [hz] at this
    exact mul_neg_of_pos_of_neg hA this

end PlasmaEnergy
