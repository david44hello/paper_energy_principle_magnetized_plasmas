-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# The calculus of the isothermal atmosphere
-/

namespace PlasmaEnergy.IsothermalCalculus

open scoped Topology

/-- The function `U`. -/
@[expose] noncomputable def U (γ β h : ℝ) : ℝ :=
  γ / (γ - 1) * (((1 + β) * Real.exp (-h) - β) ^ ((γ - 1) / γ) - 1) + (1 + β) * h

/-- The criterion for two heights with the difference `h`. -/
@[expose] def Good (γ β h : ℝ) : Prop :=
  (max 0 (1 - (γ - 1) / γ * ((1 + β) * h))) ^ (γ / (γ - 1)) ≤ (1 + β) * Real.exp (-h) - β

private noncomputable def R (β h : ℝ) : ℝ :=
  (1 + β) * Real.exp (-h) - β

private lemma R_hasDerivAt (β h : ℝ) :
    HasDerivAt (R β) (-(1 + β) * Real.exp (-h)) h := by
  unfold R
  convert (((hasDerivAt_id h).neg.exp).const_mul (1 + β)).sub_const β using 1 <;>
    simp only [Pi.neg_apply, id_eq] <;> ring

private lemma T_positive {β T : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) : 0 < T := by
  rw [hT]
  apply Real.log_pos
  exact (lt_div_iff₀ hβ).mpr (by linarith)

private lemma exp_neg_T {β T : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) :
    Real.exp (-T) = β / (1 + β) := by
  rw [hT, Real.exp_neg,
    Real.exp_log (div_pos (by linarith : 0 < 1 + β) hβ), inv_div]

private lemma R_at_T {β T : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) :
    R β T = 0 := by
  unfold R
  rw [exp_neg_T hβ hT]
  have hb : 1 + β ≠ 0 := by linarith
  field_simp [hb] <;> ring

private lemma constants_bounds {β T c : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hc : c = (1 + β) * T) :
    1 < c ∧ 1 + β < c / (c - 1) := by
  have hT0 := T_positive hβ hT
  have hb1 : 0 < 1 + β := by linarith
  have hneg_exp := Real.add_one_lt_exp (show -T ≠ 0 by
    intro hz
    linarith)
  rw [exp_neg_T hβ hT] at hneg_exp
  have hlower := (lt_div_iff₀ hb1).mp hneg_exp
  have hc1 : 1 < c := by
    rw [hc]
    nlinarith
  have heT : Real.exp T = (1 + β) / β := by
    rw [hT, Real.exp_log (div_pos hb1 hβ)]
  have hpos_exp := Real.add_one_lt_exp (ne_of_gt hT0)
  rw [heT] at hpos_exp
  have hupper := (lt_div_iff₀ hβ).mp hpos_exp
  have hβT : β * T < 1 := by
    nlinarith
  have hβc : β * c < 1 + β := by
    rw [hc]
    nlinarith [mul_lt_mul_of_pos_left hβT hb1]
  refine ⟨hc1, (lt_div_iff₀ (sub_pos.mpr hc1)).mpr ?_⟩
  nlinarith

private lemma R_nonneg {β T h : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hh : h ≤ T) :
    0 ≤ R β h := by
  have hb1 : 0 < 1 + β := by linarith
  have hmul := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hh)) hb1.le
  have hzero := R_at_T hβ hT
  dsimp [R] at hzero ⊢
  nlinarith [hmul]

private lemma R_positive {β T h : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hh : h < T) :
    0 < R β h := by
  have hb1 : 0 < 1 + β := by linarith
  have hmul := mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (neg_lt_neg hh)) hb1
  have hzero := R_at_T hβ hT
  dsimp [R] at hzero ⊢
  nlinarith [hmul]

private lemma R_negative {β T h : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hh : T < h) :
    R β h < 0 := by
  have hb1 : 0 < 1 + β := by linarith
  have hmul := mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (neg_lt_neg hh)) hb1
  have hzero := R_at_T hβ hT
  dsimp [R] at hzero ⊢
  nlinarith [hmul]

private lemma not_good_above {γ β T h : ℝ} (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hh : T < h) :
    ¬Good γ β h := by
  have hnegative := R_negative hβ hT hh
  have hnonneg :
      0 ≤ (max 0 (1 - (γ - 1) / γ * ((1 + β) * h))) ^
        (γ / (γ - 1)) :=
    Real.rpow_nonneg (le_max_left _ _) _
  intro hg
  change (max 0 (1 - (γ - 1) / γ * ((1 + β) * h))) ^
    (γ / (γ - 1)) ≤ R β h at hg
  exact (not_le_of_gt hnegative) (hnonneg.trans hg)

/-- On the nonnegative part of the residual, the criterion is equivalent to `U ≥ 0`. -/
private lemma good_iff_nonneg_U {γ β T h : ℝ} (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hh : h ≤ T) :
    Good γ β h ↔ 0 ≤ U γ β h := by
  let t : ℝ := (γ - 1) / γ
  let p : ℝ := γ / (γ - 1)
  let r : ℝ := R β h
  have hγ0 : 0 < γ := by linarith
  have hγm : 0 < γ - 1 := sub_pos.mpr hγ
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos hγ0 hγm
  have htp : t * p = 1 := by
    dsimp [t, p]
    field_simp [ne_of_gt hγ0, ne_of_gt hγm] <;> ring
  have hpt : p * t = 1 := by
    rw [mul_comm]
    exact htp
  have hr : 0 ≤ r := R_nonneg hβ hT hh
  have hrpow : 0 ≤ r ^ t := Real.rpow_nonneg hr _
  have hpower : (r ^ t) ^ p = r := by
    rw [← Real.rpow_mul hr, htp, Real.rpow_one]
  have hord := Real.rpow_le_rpow_iff
    (le_max_left (0 : ℝ) (1 - t * ((1 + β) * h))) hrpow hp
  rw [hpower] at hord
  change (max 0 (1 - t * ((1 + β) * h))) ^ p ≤ r ↔
    0 ≤ p * (r ^ t - 1) + (1 + β) * h
  rw [hord, max_le_iff]
  simp only [hrpow, true_and]
  have hid :
      p * (r ^ t - 1) + (1 + β) * h =
        p * (r ^ t - (1 - t * ((1 + β) * h))) := by
    calc
      p * (r ^ t - 1) + (1 + β) * h =
          p * (r ^ t - 1) + (p * t) * ((1 + β) * h) := by
            rw [hpt, one_mul]
      _ = p * (r ^ t - (1 - t * ((1 + β) * h))) := by ring
  rw [hid]
  constructor
  · intro hx
    exact mul_nonneg hp.le (sub_nonneg.mpr hx)
  · intro hx
    by_contra hle
    have hdiff : r ^ t - (1 - t * ((1 + β) * h)) < 0 :=
      sub_neg.mpr (lt_of_not_ge hle)
    exact (not_lt_of_ge hx) (mul_neg_of_pos_of_neg hp hdiff)

private lemma U_zero (γ β : ℝ) : U γ β 0 = 0 := by
  simp [U]

private lemma U_at_T {γ β T c : ℝ} (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hc : c = (1 + β) * T) :
    U γ β T = c - γ / (γ - 1) := by
  have hγ0 : 0 < γ := by linarith
  have ht : (γ - 1) / γ ≠ 0 :=
    div_ne_zero (ne_of_gt (sub_pos.mpr hγ)) (ne_of_gt hγ0)
  change γ / (γ - 1) * ((R β T) ^ ((γ - 1) / γ) - 1) +
    (1 + β) * T = c - γ / (γ - 1)
  rw [R_at_T hβ hT, Real.zero_rpow ht, ← hc]
  ring

private lemma U_at_T_nonneg_iff {γ β T c : ℝ} (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hc : c = (1 + β) * T)
    (hc1 : 1 < c) :
    0 ≤ U γ β T ↔ c / (c - 1) ≤ γ := by
  rw [U_at_T hγ hβ hT hc, sub_nonneg,
    div_le_iff₀ (sub_pos.mpr hγ), div_le_iff₀ (sub_pos.mpr hc1)]
  constructor <;> intro hh <;> nlinarith

/-- The positive exponent makes `U` continuous even where the residual vanishes. -/
private lemma U_continuous {γ β : ℝ} (hγ : 1 < γ) :
    Continuous (U γ β) := by
  have hγ0 : 0 < γ := by linarith
  have ht : 0 ≤ (γ - 1) / γ :=
    (div_pos (sub_pos.mpr hγ) hγ0).le
  have hr : Continuous (fun h : ℝ => (1 + β) * Real.exp (-h) - β) := by
    fun_prop
  have hp := (Real.continuous_rpow_const ht).comp hr
  unfold U
  exact (continuous_const.mul (hp.sub continuous_const)).add
    (continuous_const.mul continuous_id)

/-- The derivative is expressed using a positive denominator below the terminal height. -/
private lemma U_hasDerivAt {γ β h : ℝ} (hγ : 1 < γ)
    (hr : 0 < R β h) :
    HasDerivAt (U γ β)
      ((1 + β) * (1 - Real.exp (-h) / (R β h) ^ (1 / γ))) h := by
  have hγ0 : γ ≠ 0 := ne_of_gt (by linarith : 0 < γ)
  have hγm : γ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hγ)
  have hpt : γ / (γ - 1) * ((γ - 1) / γ) = 1 := by
    field_simp [hγ0, hγm] <;> ring
  have hpow := (Real.hasDerivAt_rpow_const
    (x := R β h) (p := (γ - 1) / γ)
    (Or.inl (ne_of_gt hr))).comp h (R_hasDerivAt β h)
  have hu : HasDerivAt (U γ β)
      (γ / (γ - 1) *
        ((((γ - 1) / γ) * (R β h) ^ (((γ - 1) / γ) - 1)) *
          (-(1 + β) * Real.exp (-h))) + (1 + β)) h := by
    convert
      (((hpow.sub_const 1).const_mul (γ / (γ - 1))).add
        ((hasDerivAt_id h).const_mul (1 + β))) using 1 <;>
      simp only [U, R, funext_iff, Pi.add_apply, Function.comp_apply, mul_one, id_eq] <;>
      simp
  have hd :
      γ / (γ - 1) *
          ((((γ - 1) / γ) * (R β h) ^ (((γ - 1) / γ) - 1)) *
            (-(1 + β) * Real.exp (-h))) + (1 + β) =
        (1 + β) *
          (1 - Real.exp (-h) * (R β h) ^ (((γ - 1) / γ) - 1)) := by
    calc
      _ = -(1 + β) * Real.exp (-h) *
          (R β h) ^ (((γ - 1) / γ) - 1) *
          (γ / (γ - 1) * ((γ - 1) / γ)) + (1 + β) := by ring
      _ = _ := by rw [hpt]; ring
  have he : ((γ - 1) / γ) - 1 = -(1 / γ) := by
    field_simp [hγ0] <;> ring
  rw [hd, he, Real.rpow_neg hr.le] at hu
  simpa only [div_eq_mul_inv] using hu

/-- Comparing the residual with the exponential power determines a negative derivative. -/
private lemma U_deriv_neg_of_residual_lt {γ β h : ℝ}
    (hγ : 1 < γ) (hβ : 0 < β) (hr : 0 < R β h)
    (hlt : R β h < (Real.exp (-h)) ^ γ) :
    deriv (U γ β) h < 0 := by
  have hγ0 : 0 < γ := by linarith
  have hs : 0 < Real.exp (-h) := Real.exp_pos (-h)
  have hmul : γ * (1 / γ) = 1 := by
    field_simp [ne_of_gt hγ0]
  have hpow := Real.rpow_lt_rpow hr.le hlt (one_div_pos.mpr hγ0)
  rw [← Real.rpow_mul hs.le, hmul, Real.rpow_one] at hpow
  have hden : 0 < (R β h) ^ (1 / γ) :=
    Real.rpow_pos_of_pos hr _
  have hratio : 1 < Real.exp (-h) / (R β h) ^ (1 / γ) :=
    (lt_div_iff₀ hden).mpr (by simpa only [one_mul] using hpow)
  rw [(U_hasDerivAt hγ hr).deriv]
  exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hratio)

/-- The reverse comparison determines a positive derivative. -/
private lemma U_deriv_pos_of_rpow_lt_residual {γ β h : ℝ}
    (hγ : 1 < γ) (hβ : 0 < β) (hr : 0 < R β h)
    (hlt : (Real.exp (-h)) ^ γ < R β h) :
    0 < deriv (U γ β) h := by
  have hγ0 : 0 < γ := by linarith
  have hs : 0 < Real.exp (-h) := Real.exp_pos (-h)
  have hmul : γ * (1 / γ) = 1 := by
    field_simp [ne_of_gt hγ0]
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hs.le γ) hlt
    (one_div_pos.mpr hγ0)
  rw [← Real.rpow_mul hs.le, hmul, Real.rpow_one] at hpow
  have hden : 0 < (R β h) ^ (1 / γ) :=
    Real.rpow_pos_of_pos hr _
  have hratio : Real.exp (-h) / (R β h) ^ (1 / γ) < 1 :=
    (div_lt_iff₀ hden).mpr (by simpa only [one_mul] using hpow)
  rw [(U_hasDerivAt hγ hr).deriv]
  exact mul_pos (by linarith) (sub_pos.mpr hratio)

/-- Above one, Bernoulli's inequality dominates the affine residual. -/
private lemma affine_lt_rpow_of_one_lt {γ β s : ℝ}
    (hγ : 1 < γ) (hsuper : 1 + β < γ) (hs : 1 < s) :
    (1 + β) * s - β < s ^ γ := by
  have hb := one_add_mul_self_lt_rpow_one_add
    (show -1 ≤ s - 1 by linarith)
    (sub_ne_zero.mpr (ne_of_gt hs)) hγ
  have hbase : 1 + (s - 1) = s := by ring
  rw [hbase] at hb
  have hlin : (1 + β) * s - β ≤ 1 + γ * (s - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsuper.le) (sub_nonneg.mpr hs.le)]
  exact hlin.trans_lt hb

/-- Below one, the same comparison holds when the slope parameter is small. -/
private lemma affine_lt_rpow_of_lt_one {γ β s : ℝ}
    (hγ : 1 < γ) (hs : 0 < s) (hs1 : s < 1) (hsmall : γ ≤ 1 + β) :
    (1 + β) * s - β < s ^ γ := by
  have hb := one_add_mul_self_lt_rpow_one_add
    (show -1 ≤ s - 1 by linarith)
    (sub_ne_zero.mpr (ne_of_lt hs1)) hγ
  have hbase : 1 + (s - 1) = s := by ring
  rw [hbase] at hb
  have hlin : (1 + β) * s - β ≤ 1 + γ * (s - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr hs1.le)]
  exact hlin.trans_lt hb

/-- Below the slope threshold, `U` strictly decreases from zero at positive heights. -/
private lemma U_negative_of_small {γ β T h : ℝ}
    (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β))
    (hsmall : γ ≤ 1 + β) (hh : h ∈ Set.Ioo 0 T) :
    U γ β h < 0 := by
  have hanti : StrictAntiOn (U γ β) (Set.Icc 0 h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) h)
      (U_continuous hγ).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hxT : x < T := hx.2.trans hh.2
    have hs1 : Real.exp (-x) < 1 := by
      simpa only [Real.exp_zero] using
        (Real.exp_lt_exp.mpr (show -x < 0 by linarith [hx.1]))
    apply U_deriv_neg_of_residual_lt hγ hβ (R_positive hβ hT hxT)
    change (1 + β) * Real.exp (-x) - β < (Real.exp (-x)) ^ γ
    exact affine_lt_rpow_of_lt_one hγ (Real.exp_pos (-x)) hs1 hsmall
  have hcomp := hanti
    (show (0 : ℝ) ∈ Set.Icc 0 h from ⟨le_rfl, hh.1.le⟩)
    (show h ∈ Set.Icc 0 h from ⟨hh.1.le, le_rfl⟩) hh.1
  simpa only [U_zero] using hcomp

/-- Above the slope threshold, decreasing towards zero gives positivity at negative heights. -/
private lemma U_positive_of_negative {γ β T h : ℝ}
    (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β))
    (hsuper : 1 + β < γ) (hh : h < 0) :
    0 < U γ β h := by
  have hT0 := T_positive hβ hT
  have hanti : StrictAntiOn (U γ β) (Set.Icc h 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc h (0 : ℝ))
      (U_continuous hγ).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hxT : x < T := hx.2.trans hT0
    have hs1 : 1 < Real.exp (-x) := by
      simpa only [Real.exp_zero] using
        (Real.exp_lt_exp.mpr (show (0 : ℝ) < -x by linarith [hx.2]))
    apply U_deriv_neg_of_residual_lt hγ hβ (R_positive hβ hT hxT)
    change (1 + β) * Real.exp (-x) - β < (Real.exp (-x)) ^ γ
    exact affine_lt_rpow_of_one_lt hγ hsuper hs1
  have hcomp := hanti
    (show h ∈ Set.Icc h 0 from ⟨le_rfl, hh.le⟩)
    (show (0 : ℝ) ∈ Set.Icc h 0 from ⟨hh.le, le_rfl⟩) hh
  simpa only [U_zero] using hcomp

/-- A positive derivative gives a smaller value arbitrarily close on the left. -/
private lemma exists_left_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {x d a : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) (ha : a < x) :
    ∃ y ∈ Set.Ioo a x, f y < f x := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  have hev : ∀ᶠ y in 𝓝[<] x, 0 < slope f x y :=
    hlim.eventually (lt_mem_nhds hd)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := min ε (x - a) / 2
  have hmin : 0 < min ε (x - a) := lt_min hε (sub_pos.mpr ha)
  have hδ0 : 0 < δ := by
    dsimp [δ]
    linarith
  have hδε : δ < ε := by
    dsimp [δ]
    linarith [min_le_left ε (x - a)]
  have hδa : δ < x - a := by
    dsimp [δ]
    linarith [min_le_right ε (x - a)]
  let y : ℝ := x - δ
  have hyx : y < x := by
    dsimp [y]
    linarith
  have hay : a < y := by
    dsimp [y]
    linarith
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
    dsimp [y]
    linarith
  have hslope : 0 < slope f x y := hball ⟨hyball, hyx⟩
  have hprod : 0 < (y - x)⁻¹ * (f y - f x) := by
    simpa only [slope_def_module, smul_eq_mul] using hslope
  have hdiv : 0 < (f y - f x) / (y - x) := by
    simpa only [div_eq_mul_inv, mul_comm] using hprod
  refine ⟨y, ⟨hay, hyx⟩, ?_⟩
  by_contra hnot
  have hnonneg : 0 ≤ f y - f x :=
    sub_nonneg.mpr (le_of_not_gt hnot)
  have hnonpos : (f y - f x) / (y - x) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr hyx.le)
  exact (not_lt_of_ge hnonpos) hdiv

/-- Between the zero of the affine residual and one, its difference from the power
changes sign exactly once. -/
private lemma residual_power_single_crossing {γ β : ℝ}
    (hγ : 1 < γ) (hβ : 0 < β) (hsuper : 1 + β < γ) :
    ∃ s₁ ∈ Set.Ioo (β / (1 + β)) 1,
      (∀ s ∈ Set.Ioo (β / (1 + β)) s₁,
        (1 + β) * s - β < s ^ γ) ∧
      (∀ s ∈ Set.Ioo s₁ 1,
        s ^ γ < (1 + β) * s - β) := by
  have hb1 : 0 < 1 + β := by linarith
  have hb0 : 0 < β / (1 + β) := div_pos hβ hb1
  have hb_lt_one : β / (1 + β) < 1 :=
    (div_lt_iff₀ hb1).mpr (by linarith)
  let f : ℝ → ℝ := fun s => s ^ γ - ((1 + β) * s - β)
  have hf1 : f 1 = 0 := by
    simp [f]
  have hfderiv : HasDerivAt f (γ - (1 + β)) 1 := by
    have hp := Real.hasDerivAt_rpow_const
      (x := (1 : ℝ)) (p := γ) (Or.inl one_ne_zero)
    convert
      hp.sub (((hasDerivAt_id (1 : ℝ)).const_mul (1 + β)).sub_const β)
      using 1 <;>
      simp only [f, funext_iff, Pi.sub_apply, id_eq, mul_one, Real.one_rpow] <;>
      simp
  obtain ⟨d, hd, hfd⟩ :=
    exists_left_lt_of_hasDerivAt_pos hfderiv (sub_pos.mpr hsuper) hb_lt_one
  rw [hf1] at hfd
  have hfcont : Continuous f := by
    dsimp [f]
    exact (Real.continuous_rpow_const (show 0 ≤ γ by linarith)).sub
      ((continuous_const.mul continuous_id).sub continuous_const)
  have hfb : 0 < f (β / (1 + β)) := by
    have hz : (1 + β) * (β / (1 + β)) - β = 0 := by
      field_simp [ne_of_gt hb1] <;> ring
    dsimp [f]
    rw [hz, sub_zero]
    exact Real.rpow_pos_of_pos hb0 _
  have hex : ∃ s₁ ∈ Set.Icc (β / (1 + β)) d, f s₁ = 0 :=
    intermediate_value_Icc' hd.1.le hfcont.continuousOn ⟨hfd.le, hfb.le⟩
  obtain ⟨s₁, hs₁, hzero⟩ := hex
  have hbs₁ : β / (1 + β) < s₁ := by
    rcases lt_or_eq_of_le hs₁.1 with hh | hh
    · exact hh
    · rw [← hh] at hzero
      linarith
  have hs₁d : s₁ < d := by
    rcases lt_or_eq_of_le hs₁.2 with hh | hh
    · exact hh
    · rw [hh] at hzero
      linarith
  have hs₁one : s₁ < 1 := hs₁d.trans hd.2
  have hroot : s₁ ^ γ = (1 + β) * s₁ - β := by
    change s₁ ^ γ - ((1 + β) * s₁ - β) = 0 at hzero
    exact sub_eq_zero.mp hzero
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun s : ℝ => s ^ γ) :=
    strictConvexOn_rpow hγ
  have hsecant :
      ((1 : ℝ) ^ γ - s₁ ^ γ) / (1 - s₁) = 1 + β := by
    rw [Real.one_rpow, hroot]
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr hs₁one))).mpr
    ring
  refine ⟨s₁, ⟨hbs₁, hs₁one⟩, ?_, ?_⟩
  · intro s hs
    have hsl := hconv.slope_strict_mono_adjacent
      (show s ∈ Set.Ici (0 : ℝ) from (hb0.trans hs.1).le)
      (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
      hs.2 hs₁one
    rw [hsecant] at hsl
    have hlt := (div_lt_iff₀ (sub_pos.mpr hs.2)).mp hsl
    rw [hroot] at hlt
    nlinarith only [hlt]
  · intro s hs
    have hsl := hconv.slope_strict_mono_adjacent
      (show s₁ ∈ Set.Ici (0 : ℝ) from (hb0.trans hbs₁).le)
      (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
      hs.1 hs.2
    simp only [Real.one_rpow, hroot] at hsl
    have hcross := (div_lt_div_iff₀
      (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)).mp hsl
    have hweighted :
        s ^ γ * (1 - s₁) < ((1 + β) * s - β) * (1 - s₁) := by
      nlinarith only [hcross]
    by_contra hn
    have hnonneg :
        0 ≤ (s ^ γ - ((1 + β) * s - β)) * (1 - s₁) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
        (sub_pos.mpr hs₁one).le
    nlinarith only [hweighted, hnonneg]

/-- Above the slope threshold, the positive-height interval has one turning point. -/
private lemma U_positive_unimodal {γ β T : ℝ}
    (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) (hsuper : 1 + β < γ) :
    ∃ a ∈ Set.Ioo 0 T,
      StrictMonoOn (U γ β) (Set.Icc 0 a) ∧
      StrictAntiOn (U γ β) (Set.Icc a T) := by
  obtain ⟨s₁, hs₁, hleft, hright⟩ :=
    residual_power_single_crossing hγ hβ hsuper
  have hb1 : 0 < 1 + β := by linarith
  have hs₁0 : 0 < s₁ := (div_pos hβ hb1).trans hs₁.1
  let a : ℝ := -Real.log s₁
  have hea : Real.exp (-a) = s₁ := by
    dsimp [a]
    rw [neg_neg, Real.exp_log hs₁0]
  have ha0 : 0 < a := by
    have hexp : Real.exp (-a) < Real.exp 0 := by
      rw [hea, Real.exp_zero]
      exact hs₁.2
    have hh := Real.exp_lt_exp.mp hexp
    linarith
  have haT : a < T := by
    have hexp : Real.exp (-T) < Real.exp (-a) := by
      rw [hea, exp_neg_T hβ hT]
      exact hs₁.1
    have hh := Real.exp_lt_exp.mp hexp
    linarith
  refine ⟨a, ⟨ha0, haT⟩, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) a)
      (U_continuous hγ).continuousOn
    intro h hh
    rw [interior_Icc] at hh
    have hhT : h < T := hh.2.trans haT
    have hslow : s₁ < Real.exp (-h) := by
      rw [← hea]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hh.2)
    have hsone : Real.exp (-h) < 1 := by
      simpa only [Real.exp_zero] using
        (Real.exp_lt_exp.mpr (show -h < 0 by linarith [hh.1]))
    apply U_deriv_pos_of_rpow_lt_residual hγ hβ (R_positive hβ hT hhT)
    change (Real.exp (-h)) ^ γ < (1 + β) * Real.exp (-h) - β
    exact hright (Real.exp (-h)) ⟨hslow, hsone⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc a T)
      (U_continuous hγ).continuousOn
    intro h hh
    rw [interior_Icc] at hh
    have hslow : β / (1 + β) < Real.exp (-h) := by
      rw [← exp_neg_T hβ hT]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hh.2)
    have hsup : Real.exp (-h) < s₁ := by
      rw [← hea]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hh.1)
    apply U_deriv_neg_of_residual_lt hγ hβ (R_positive hβ hT hh.2)
    change (1 + β) * Real.exp (-h) - β < (Real.exp (-h)) ^ γ
    exact hleft (Real.exp (-h)) ⟨hslow, hsup⟩

/--
Below the slope threshold, `U` is negative at positive heights.
Above it, `U` is positive at negative heights and has one increasing
branch followed by one decreasing branch on the positive interval.
-/
private lemma U_geometry {γ β T : ℝ} (hγ : 1 < γ) (hβ : 0 < β)
    (hT : T = Real.log ((1 + β) / β)) :
    (γ ≤ 1 + β → ∀ h ∈ Set.Ioo 0 T, U γ β h < 0) ∧
    (1 + β < γ →
      (∀ h < 0, 0 < U γ β h) ∧
      ContinuousOn (U γ β) (Set.Icc 0 T) ∧
      ∃ a ∈ Set.Ioo 0 T,
        StrictMonoOn (U γ β) (Set.Icc 0 a) ∧
        StrictAntiOn (U γ β) (Set.Icc a T)) := by
  constructor
  · intro hsmall h hh
    exact U_negative_of_small hγ hβ hT hsmall hh
  · intro hsuper
    refine ⟨?_, (U_continuous hγ).continuousOn, ?_⟩
    · intro h hh
      exact U_positive_of_negative hγ hβ hT hsuper hh
    · exact U_positive_unimodal hγ hβ hT hsuper

/-- A unimodal function with a negative right endpoint has one positive zero. -/
private lemma unimodal_negative_endpoint {f : ℝ → ℝ} {a T : ℝ}
    (ha : 0 < a) (haT : a < T) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Set.Icc 0 T))
    (hmono : StrictMonoOn f (Set.Icc 0 a))
    (hanti : StrictAntiOn f (Set.Icc a T)) (hfT : f T < 0) :
    ∃ Hc ∈ Set.Ioo 0 T,
      (∀ h ∈ Set.Ioo 0 T, f h = 0 ↔ h = Hc) ∧
      (∀ h ∈ Set.Icc 0 Hc, 0 ≤ f h) ∧
      (∀ h ∈ Set.Ioo Hc T, f h < 0) := by
  have hfa : 0 < f a := by
    have hx := hmono
      (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha.le⟩)
      (show a ∈ Set.Icc 0 a from ⟨ha.le, le_rfl⟩) ha
    simpa only [hf0] using hx
  have hcont' : ContinuousOn f (Set.Icc a T) :=
    hcont.mono (by
      intro x hx
      exact ⟨ha.le.trans hx.1, hx.2⟩)
  have hex : ∃ x ∈ Set.Icc a T, f x = 0 :=
    intermediate_value_Icc' haT.le hcont' ⟨hfT.le, hfa.le⟩
  obtain ⟨Hc, hHc, hfHc⟩ := hex
  have haHc : a < Hc := by
    rcases lt_or_eq_of_le hHc.1 with hh | hh
    · exact hh
    · rw [← hh] at hfHc
      linarith
  have hHcT : Hc < T := by
    rcases lt_or_eq_of_le hHc.2 with hh | hh
    · exact hh
    · rw [hh] at hfHc
      linarith
  refine ⟨Hc, ⟨ha.trans haHc, hHcT⟩, ?_, ?_, ?_⟩
  · intro h hh
    constructor
    · intro hfh
      by_cases hha : h ≤ a
      · have hpos : 0 < f h := by
          have hx := hmono
            (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha.le⟩)
            (show h ∈ Set.Icc 0 a from ⟨hh.1.le, hha⟩) hh.1
          simpa only [hf0] using hx
        exfalso
        linarith
      · have hhin : h ∈ Set.Icc a T :=
          ⟨(lt_of_not_ge hha).le, hh.2.le⟩
        exact hanti.injOn hhin hHc (hfh.trans hfHc.symm)
    · intro heq
      simpa only [heq] using hfHc
  · intro h hh
    by_cases hha : h ≤ a
    · have hx := hmono.monotoneOn
        (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha.le⟩)
        (show h ∈ Set.Icc 0 a from ⟨hh.1, hha⟩) hh.1
      simpa only [hf0] using hx
    · have hhin : h ∈ Set.Icc a T :=
        ⟨(lt_of_not_ge hha).le, hh.2.trans hHc.2⟩
      have hx := hanti.antitoneOn hhin hHc hh.2
      simpa only [hfHc] using hx
  · intro h hh
    have hhin : h ∈ Set.Icc a T :=
      ⟨(haHc.trans hh.1).le, hh.2.le⟩
    have hx := hanti hHc hhin hh.1
    simpa only [hfHc] using hx

/-- Both branches of a unimodal function are nonnegative if its endpoints are. -/
private lemma unimodal_nonneg {f : ℝ → ℝ} {a T : ℝ}
    (ha : 0 < a) (haT : a < T) (hf0 : f 0 = 0)
    (hmono : StrictMonoOn f (Set.Icc 0 a))
    (hanti : StrictAntiOn f (Set.Icc a T)) (hfT : 0 ≤ f T) :
    ∀ h ∈ Set.Icc 0 T, 0 ≤ f h := by
  intro h hh
  by_cases hha : h ≤ a
  · have hx := hmono.monotoneOn
      (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha.le⟩)
      (show h ∈ Set.Icc 0 a from ⟨hh.1, hha⟩) hh.1
    simpa only [hf0] using hx
  · have hhin : h ∈ Set.Icc a T :=
      ⟨(lt_of_not_ge hha).le, hh.2⟩
    have hx := hanti.antitoneOn hhin
      (show T ∈ Set.Icc a T from ⟨haT.le, le_rfl⟩) hh.2
    exact hfT.trans hx

theorem critical_thickness {γ β T c : ℝ} (hγ : 1 < γ) (hβ : 0 < β) (hT : T = Real.log ((1 + β) / β))
    (hc : c = (1 + β) * T) :
    1 < c ∧ 1 + β < c / (c - 1) ∧
    (γ ≤ 1 + β → ∀ H > 0, ∃ h ∈ Set.Ioo 0 H, ¬Good γ β h) ∧
    (1 + β < γ → γ < c / (c - 1) → ∃ Hc ∈ Set.Ioo 0 T, (∀ h ∈ Set.Ioo 0 T, U γ β h = 0 ↔ h = Hc) ∧
      ∀ H > 0, (∀ h ∈ Set.Icc (-H) H, Good γ β h) ↔ H ≤ Hc) ∧
    (c / (c - 1) ≤ γ → ∀ H > 0, (∀ h ∈ Set.Icc (-H) H, Good γ β h) ↔ H ≤ T) := by
  obtain ⟨hc1, hthreshold⟩ := constants_bounds hβ hT hc
  have hT0 := T_positive hβ hT
  have hgeom := U_geometry hγ hβ hT
  refine ⟨hc1, hthreshold, ?_, ?_, ?_⟩
  · intro hsmall H hH
    have hmin : 0 < min H T := lt_min hH hT0
    have hh0 : 0 < min H T / 2 := by linarith
    have hhH : min H T / 2 < H := by
      linarith [min_le_left H T]
    have hhT : min H T / 2 < T := by
      linarith [min_le_right H T]
    refine ⟨min H T / 2, ⟨hh0, hhH⟩, ?_⟩
    intro hg
    have hnonneg := (good_iff_nonneg_U hγ hβ hT hhT.le).mp hg
    have hnegative := hgeom.1 hsmall (min H T / 2) ⟨hh0, hhT⟩
    linarith
  · intro hsuper hsub
    obtain ⟨hneg, hcont, a, ha, hmono, hanti⟩ := hgeom.2 hsuper
    have hUT : U γ β T < 0 := by
      by_contra hh
      have hbound :=
        (U_at_T_nonneg_iff hγ hβ hT hc hc1).mp (le_of_not_gt hh)
      linarith
    obtain ⟨Hc, hHc, hunique, hnonneg, hnegative⟩ :=
      unimodal_negative_endpoint ha.1 ha.2 (U_zero γ β)
        hcont hmono hanti hUT
    refine ⟨Hc, hHc, hunique, ?_⟩
    intro H hH
    constructor
    · intro hall
      by_contra hle
      have hHcH : Hc < H := lt_of_not_ge hle
      have hmin : Hc < min H T := lt_min hHcH hHc.2
      let x : ℝ := (Hc + min H T) / 2
      have hxHc : Hc < x := by
        dsimp [x]
        linarith
      have hxT : x < T := by
        dsimp [x]
        linarith [min_le_right H T, hHc.2]
      have hxH : x ≤ H := by
        dsimp [x]
        linarith [min_le_left H T]
      have hxlower : -H ≤ x := by
        have hHc0 := hHc.1
        linarith
      have hxnonneg :=
        (good_iff_nonneg_U hγ hβ hT hxT.le).mp
          (hall x ⟨hxlower, hxH⟩)
      have hxnegative := hnegative x ⟨hxHc, hxT⟩
      linarith
    · intro hHHc h hh
      have hhT : h ≤ T := (hh.2.trans hHHc).trans hHc.2.le
      apply (good_iff_nonneg_U hγ hβ hT hhT).mpr
      by_cases hh0 : h < 0
      · exact (hneg h hh0).le
      · exact hnonneg h ⟨le_of_not_gt hh0, hh.2.trans hHHc⟩
  · intro hhigh H hH
    have hsuper : 1 + β < γ := lt_of_lt_of_le hthreshold hhigh
    obtain ⟨hneg, hcont, a, ha, hmono, hanti⟩ := hgeom.2 hsuper
    have hUT : 0 ≤ U γ β T :=
      (U_at_T_nonneg_iff hγ hβ hT hc hc1).mpr hhigh
    have hnonneg := unimodal_nonneg ha.1 ha.2 (U_zero γ β) hmono hanti hUT
    constructor
    · intro hall
      by_contra hle
      have hTH : T < H := lt_of_not_ge hle
      exact (not_good_above hβ hT hTH)
        (hall H ⟨by linarith, le_rfl⟩)
    · intro hHT h hh
      have hhT : h ≤ T := hh.2.trans hHT
      apply (good_iff_nonneg_U hγ hβ hT hhT).mpr
      by_cases hh0 : h < 0
      · exact (hneg h hh0).le
      · exact hnonneg h ⟨le_of_not_gt hh0, hhT⟩

end PlasmaEnergy.IsothermalCalculus
