-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# A quadratic form that is non-negative at every height

The second variation of the energy of one vertical line, after a derivative has been added.
-/

noncomputable section

namespace PlasmaEnergy.LinearForm

private def q (y : ℝ) : ℝ :=
  1 + 209 * y + 802 * y ^ 2 - 940 * y ^ 3 + 330 * y ^ 4

private def q1 (y : ℝ) : ℝ :=
  209 + 1604 * y - 2820 * y ^ 2 + 1320 * y ^ 3

private def q2 (y : ℝ) : ℝ :=
  1604 - 5640 * y + 3960 * y ^ 2

private def profile (z : ℝ) : ℝ :=
  z * q (1 - z) + 1 / 5000

private def profileDeriv (z : ℝ) : ℝ :=
  q (1 - z) - z * q1 (1 - z)

private def profileSecond (z : ℝ) : ℝ :=
  -2 * q1 (1 - z) + z * q2 (1 - z)

private def heightFactor (z : ℝ) : ℝ :=
  21 - 20 * z

private def weightDenom (z : ℝ) : ℝ :=
  47 / 20 + 5 / 3 * heightFactor z

private def weight (z : ℝ) : ℝ :=
  (47 / 20) * (5 / 3) * heightFactor z / weightDenom z

private def weightDeriv (z : ℝ) : ℝ :=
  -20 * (47 / 20) ^ 2 * (5 / 3) / (weightDenom z) ^ 2

private def riccati (z : ℝ) : ℝ :=
  weight z * profileDeriv z / profile z

private def riccatiSlope (z : ℝ) : ℝ :=
  (weightDeriv z * profileDeriv z + weight z * profileSecond z) / profile z -
    weight z * (profileDeriv z) ^ 2 / (profile z) ^ 2

private def certificatePolynomial (y : ℝ) : ℝ :=
  6377177 + 28694394 * y - 560143776 * y ^ 2 - 425009012 * y ^ 3 +
    11525268420 * y ^ 4 - 10398060480 * y ^ 5 -
    27429120000 * y ^ 6 + 31680000000 * y ^ 7

private def defect (z : ℝ) : ℝ :=
  -(weightDenom z * (heightFactor z) ^ 2 * profileSecond z +
    (24 * weightDenom z - 20 * (47 / 20)) * heightFactor z * profileDeriv z +
    (240 / ((47 / 20) * (5 / 3))) * (weightDenom z) ^ 2 * profile z)

private lemma hasDerivAt_q (y : ℝ) : HasDerivAt q (q1 y) y := by
  have hid := hasDerivAt_id y
  have h :=
    ((((hasDerivAt_const y (1 : ℝ)).add (hid.const_mul 209)).add
      ((hid.pow 2).const_mul 802)).sub
      ((hid.pow 3).const_mul 940)).add
      ((hid.pow 4).const_mul 330)
  convert h using 1 <;>
    first
    | rfl
    | norm_num [q1, id_eq] <;> ring

private lemma hasDerivAt_q1 (y : ℝ) : HasDerivAt q1 (q2 y) y := by
  have hid := hasDerivAt_id y
  have h :=
    (((hasDerivAt_const y (209 : ℝ)).add (hid.const_mul 1604)).sub
      ((hid.pow 2).const_mul 2820)).add
      ((hid.pow 3).const_mul 1320)
  convert h using 1 <;>
    first
    | rfl
    | norm_num [q2, id_eq] <;> ring

private lemma hasDerivAt_one_sub (z : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
  convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z) using 1 <;>
    first
    | rfl
    | norm_num

private lemma hasDerivAt_profile (z : ℝ) :
    HasDerivAt profile (profileDeriv z) z := by
  have hq := (hasDerivAt_q (1 - z)).comp z (hasDerivAt_one_sub z)
  have h := ((hasDerivAt_id z).mul hq).add
    (hasDerivAt_const z (1 / 5000 : ℝ))
  convert h using 1 <;>
    first
    | rfl
    | simp only [profileDeriv, Function.comp_apply, id_eq]
      ring

private lemma hasDerivAt_profileDeriv (z : ℝ) :
    HasDerivAt profileDeriv (profileSecond z) z := by
  have hq := (hasDerivAt_q (1 - z)).comp z (hasDerivAt_one_sub z)
  have hq1 := (hasDerivAt_q1 (1 - z)).comp z (hasDerivAt_one_sub z)
  have h := hq.sub ((hasDerivAt_id z).mul hq1)
  convert h using 1 <;>
    first
    | rfl
    | simp only [profileSecond, Function.comp_apply, id_eq]
      ring

private lemma hasDerivAt_heightFactor (z : ℝ) :
    HasDerivAt heightFactor (-20) z := by
  convert (hasDerivAt_const z (21 : ℝ)).sub
    ((hasDerivAt_id z).const_mul 20) using 1 <;>
    first
    | rfl
    | norm_num

private lemma hasDerivAt_weightDenom (z : ℝ) :
    HasDerivAt weightDenom ((5 / 3 : ℝ) * (-20)) z := by
  convert (hasDerivAt_const z (47 / 20 : ℝ)).add
    ((hasDerivAt_heightFactor z).const_mul (5 / 3)) using 1 <;>
    first
    | rfl
    | norm_num

private lemma hasDerivAt_weight (z : ℝ) (hd : weightDenom z ≠ 0) :
    HasDerivAt weight (weightDeriv z) z := by
  have h :=
    ((hasDerivAt_heightFactor z).const_mul ((47 / 20 : ℝ) * (5 / 3))).div
      (hasDerivAt_weightDenom z) hd
  convert h using 1 <;>
    first
    | rfl
    | simp only [weightDeriv]
      field_simp [hd] <;>
        simp only [weightDenom] <;> ring

private lemma hasDerivAt_riccati (z : ℝ)
    (hd : weightDenom z ≠ 0) (hu : profile z ≠ 0) :
    HasDerivAt riccati (riccatiSlope z) z := by
  have h :=
    ((hasDerivAt_weight z hd).mul (hasDerivAt_profileDeriv z)).div
      (hasDerivAt_profile z) hu
  convert h using 1 <;>
    first
    | rfl
    | simp only [riccatiSlope, Pi.mul_apply]
      field_simp [hu] <;> ring

private lemma q_pos {y : ℝ} (hy : 0 ≤ y) : 0 < q y := by
  have hquadratic : 0 < 802 - 940 * y + 330 * y ^ 2 := by
    nlinarith [sq_nonneg (330 * y - 470)]
  have hproduct :
      0 ≤ y ^ 2 * (802 - 940 * y + 330 * y ^ 2) :=
    mul_nonneg (sq_nonneg y) (le_of_lt hquadratic)
  dsimp [q]
  nlinarith

private lemma profile_pos {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < profile z := by
  have hq : 0 < q (1 - z) := q_pos (by linarith [hz.2])
  have hproduct : 0 ≤ z * q (1 - z) :=
    mul_nonneg hz.1 (le_of_lt hq)
  dsimp [profile]
  linarith

private lemma heightFactor_pos {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < heightFactor z := by
  dsimp [heightFactor]
  linarith [hz.2]

private lemma weightDenom_pos {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < weightDenom z := by
  have hp := heightFactor_pos hz
  dsimp [weightDenom]
  positivity

private lemma riccatiSlope_continuousAt {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt riccatiSlope z := by
  have hd : weightDenom z ≠ 0 := ne_of_gt (weightDenom_pos hz)
  have hu : profile z ≠ 0 := ne_of_gt (profile_pos hz)
  have ha : ContinuousAt weight z :=
    (hasDerivAt_weight z hd).continuousAt
  have ha1 : ContinuousAt weightDeriv z := by
    unfold weightDeriv
    exact continuousAt_const.div
      ((hasDerivAt_weightDenom z).continuousAt.pow 2) (pow_ne_zero 2 hd)
  have hv : ContinuousAt profile z := (hasDerivAt_profile z).continuousAt
  have hv1 : ContinuousAt profileDeriv z :=
    (hasDerivAt_profileDeriv z).continuousAt
  have hv2 : ContinuousAt profileSecond z := by
    unfold profileSecond q1 q2
    fun_prop
  unfold riccatiSlope
  exact (((ha1.mul hv1).add (ha.mul hv2)).div hv hu).sub
    ((ha.mul (hv1.pow 2)).div (hv.pow 2) (pow_ne_zero 2 hu))

/-- Taylor coefficients of the shifted certificate polynomial, with its lower bound subtracted. -/
private def certificateTaylor (a : ℝ) : Fin 8 → ℝ :=
  ![certificatePolynomial a - 25380,
    28694394 - 2 * 560143776 * a - 3 * 425009012 * a ^ 2 +
      4 * 11525268420 * a ^ 3 - 5 * 10398060480 * a ^ 4 -
      6 * 27429120000 * a ^ 5 + 7 * 31680000000 * a ^ 6,
    -560143776 - 3 * 425009012 * a + 6 * 11525268420 * a ^ 2 -
      10 * 10398060480 * a ^ 3 - 15 * 27429120000 * a ^ 4 +
      21 * 31680000000 * a ^ 5,
    -425009012 + 4 * 11525268420 * a - 10 * 10398060480 * a ^ 2 -
      20 * 27429120000 * a ^ 3 + 35 * 31680000000 * a ^ 4,
    11525268420 - 5 * 10398060480 * a - 15 * 27429120000 * a ^ 2 +
      35 * 31680000000 * a ^ 3,
    -10398060480 - 6 * 27429120000 * a + 21 * 31680000000 * a ^ 2,
    -27429120000 + 7 * 31680000000 * a,
    31680000000]

/-- Coefficients for a homogeneous Bernstein representation on `[a, a + h]`. -/
private def certificateBernsteinCoeff (a h : ℝ) : Fin 8 → ℝ :=
  ![certificateTaylor a 0,
    7 * certificateTaylor a 0 + h * certificateTaylor a 1,
    21 * certificateTaylor a 0 + 6 * h * certificateTaylor a 1 +
      h ^ 2 * certificateTaylor a 2,
    35 * certificateTaylor a 0 + 15 * h * certificateTaylor a 1 +
      5 * h ^ 2 * certificateTaylor a 2 + h ^ 3 * certificateTaylor a 3,
    35 * certificateTaylor a 0 + 20 * h * certificateTaylor a 1 +
      10 * h ^ 2 * certificateTaylor a 2 + 4 * h ^ 3 * certificateTaylor a 3 +
      h ^ 4 * certificateTaylor a 4,
    21 * certificateTaylor a 0 + 15 * h * certificateTaylor a 1 +
      10 * h ^ 2 * certificateTaylor a 2 + 6 * h ^ 3 * certificateTaylor a 3 +
      3 * h ^ 4 * certificateTaylor a 4 + h ^ 5 * certificateTaylor a 5,
    7 * certificateTaylor a 0 + 6 * h * certificateTaylor a 1 +
      5 * h ^ 2 * certificateTaylor a 2 + 4 * h ^ 3 * certificateTaylor a 3 +
      3 * h ^ 4 * certificateTaylor a 4 + 2 * h ^ 5 * certificateTaylor a 5 +
      h ^ 6 * certificateTaylor a 6,
    certificateTaylor a 0 + h * certificateTaylor a 1 +
      h ^ 2 * certificateTaylor a 2 + h ^ 3 * certificateTaylor a 3 +
      h ^ 4 * certificateTaylor a 4 + h ^ 5 * certificateTaylor a 5 +
      h ^ 6 * certificateTaylor a 6 + h ^ 7 * certificateTaylor a 7]

private lemma certificatePolynomial_bernstein (a h y : ℝ) :
    h ^ 7 * (certificatePolynomial y - 25380) =
      ∑ i : Fin 8,
        certificateBernsteinCoeff a h i *
          (y - a) ^ (i : ℕ) * (a + h - y) ^ (7 - (i : ℕ)) := by
  norm_num [Fin.sum_univ_succ, certificateBernsteinCoeff,
    certificateTaylor, certificatePolynomial] <;> ring

/-! The nine intervals `[a, a + h]` on which the coefficients are not negative. They cover `[0, 1]`. -/

private lemma coeff_nonneg_1 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff 0 (1 / 8) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_2 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (1 / 8) (1 / 16) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_3 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (3 / 16) (1 / 32) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_4 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (7 / 32) (1 / 32) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_5 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (1 / 4) (1 / 4) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_6 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (1 / 2) (1 / 8) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_7 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (5 / 8) (1 / 16) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_8 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (11 / 16) (1 / 16) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma coeff_nonneg_9 (i : Fin 8) : 0 ≤ certificateBernsteinCoeff (3 / 4) (1 / 4) i := by
  fin_cases i <;> norm_num [certificateBernsteinCoeff, certificateTaylor, certificatePolynomial]

private lemma exists_interval (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a h : ℝ, 0 < h ∧ a ≤ y ∧ y ≤ a + h ∧ ∀ i : Fin 8, 0 ≤ certificateBernsteinCoeff a h i := by
  have h0 := hy.1
  rcases le_total y (1 / 8) with h1 | h1
  · exact ⟨0, 1 / 8, by norm_num, h0, by linarith, coeff_nonneg_1⟩
  rcases le_total y (3 / 16) with h2 | h2
  · exact ⟨1 / 8, 1 / 16, by norm_num, h1, by linarith, coeff_nonneg_2⟩
  rcases le_total y (7 / 32) with h3 | h3
  · exact ⟨3 / 16, 1 / 32, by norm_num, h2, by linarith, coeff_nonneg_3⟩
  rcases le_total y (1 / 4) with h4 | h4
  · exact ⟨7 / 32, 1 / 32, by norm_num, h3, by linarith, coeff_nonneg_4⟩
  rcases le_total y (1 / 2) with h5 | h5
  · exact ⟨1 / 4, 1 / 4, by norm_num, h4, by linarith, coeff_nonneg_5⟩
  rcases le_total y (5 / 8) with h6 | h6
  · exact ⟨1 / 2, 1 / 8, by norm_num, h5, by linarith, coeff_nonneg_6⟩
  rcases le_total y (11 / 16) with h7 | h7
  · exact ⟨5 / 8, 1 / 16, by norm_num, h6, by linarith, coeff_nonneg_7⟩
  rcases le_total y (3 / 4) with h8 | h8
  · exact ⟨11 / 16, 1 / 16, by norm_num, h7, by linarith, coeff_nonneg_8⟩
  exact ⟨3 / 4, 1 / 4, by norm_num, h8, by linarith [hy.2], coeff_nonneg_9⟩

/-- A lower bound for the polynomial controlling the Riccati defect. -/
private lemma certificatePolynomial_lower (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    25380 ≤ certificatePolynomial y := by
  obtain ⟨a, h, hh0, hlo, hhi, hc⟩ := exists_interval y hy
  have hl : 0 ≤ y - a := sub_nonneg.2 hlo
  have hr : 0 ≤ a + h - y := sub_nonneg.2 hhi
  have hsum :
      0 ≤ ∑ i : Fin 8,
        certificateBernsteinCoeff a h i *
          (y - a) ^ (i : ℕ) * (a + h - y) ^ (7 - (i : ℕ)) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg
      (mul_nonneg (hc i) (pow_nonneg hl _))
      (pow_nonneg hr _)
  have hprod : 0 ≤ h ^ 7 * (certificatePolynomial y - 25380) := by
    rw [certificatePolynomial_bernstein a h y]
    exact hsum
  have hh : 0 < h ^ 7 := pow_pos hh0 7
  by_contra hn
  exact (not_lt_of_ge hprod)
    (mul_neg_of_pos_of_neg hh (sub_neg.mpr (lt_of_not_ge hn)))

private lemma defect_eq (z : ℝ) :
    defect z =
      certificatePolynomial (1 - z) / 1410 -
        (240 / ((47 / 20) * (5 / 3))) * (weightDenom z) ^ 2 / 5000 := by
  unfold defect certificatePolynomial weightDenom heightFactor
    profile profileDeriv profileSecond q q1 q2
  ring

private lemma defect_nonneg {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ defect z := by
  have hd0 : 0 ≤ weightDenom z := le_of_lt (weightDenom_pos hz)
  have hdmax : weightDenom z ≤ (747 / 20 : ℝ) := by
    dsimp [weightDenom, heightFactor]
    linarith [hz.1]
  have hsq : (weightDenom z) ^ 2 ≤ (747 / 20 : ℝ) ^ 2 := by
    have hm :
        0 ≤ ((747 / 20 : ℝ) - weightDenom z) *
          ((747 / 20 : ℝ) + weightDenom z) :=
      mul_nonneg (sub_nonneg.mpr hdmax) (by positivity)
    nlinarith
  have hcorrection :
      (240 / ((47 / 20 : ℝ) * (5 / 3))) * (weightDenom z) ^ 2 / 5000 ≤ 18 := by
    nlinarith [hsq]
  have hy : 1 - z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hpoly := certificatePolynomial_lower (1 - z) hy
  rw [defect_eq]
  linarith

/-- Completing the two squares reduces the quadratic form to the defect. -/
private lemma algebraic_bound
    (p u u1 u2 x v j : ℝ) (hp : 0 < p) (hu : 0 < u)
    (hD : 0 ≤
      -((47 / 20 + 5 / 3 * p) * p ^ 2 * u2 +
        (24 * (47 / 20 + 5 / 3 * p) - 20 * (47 / 20)) * p * u1 +
        (240 / ((47 / 20) * (5 / 3))) * (47 / 20 + 5 / 3 * p) ^ 2 * u)) :
    ((-20 * (47 / 20) ^ 2 * (5 / 3) / (47 / 20 + 5 / 3 * p) ^ 2 * u1 +
        ((47 / 20) * (5 / 3) * p / (47 / 20 + 5 / 3 * p)) * u2) / u -
        ((47 / 20) * (5 / 3) * p / (47 / 20 + 5 / 3 * p)) * u1 ^ 2 / u ^ 2) *
        x ^ 2 +
      2 * (((47 / 20) * (5 / 3) * p / (47 / 20 + 5 / 3 * p)) * u1 / u) * x * v
      ≤ 5 / 3 * p * j ^ 2 - 40 * x * j + 47 / 20 * (v - j) ^ 2 := by
  let d : ℝ := 47 / 20 + 5 / 3 * p
  let a : ℝ := (47 / 20) * (5 / 3) * p / d
  let D : ℝ :=
    -(d * p ^ 2 * u2 +
      (24 * d - 20 * (47 / 20)) * p * u1 +
      (240 / ((47 / 20) * (5 / 3))) * d ^ 2 * u)
  let r : ℝ := a * u1 / u
  let rd : ℝ :=
    (-20 * (47 / 20) ^ 2 * (5 / 3) / d ^ 2 * u1 + a * u2) / u -
      a * u1 ^ 2 / u ^ 2
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hD' : 0 ≤ D := hD
  change rd * x ^ 2 + 2 * r * x * v ≤
    5 / 3 * p * j ^ 2 - 40 * x * j + 47 / 20 * (v - j) ^ 2
  have hid :
      (5 / 3 * p * j ^ 2 - 40 * x * j + 47 / 20 * (v - j) ^ 2) -
          (rd * x ^ 2 + 2 * r * x * v) =
        d * (j - (20 * x + 47 / 20 * v) / d) ^ 2 +
          a * (v - 12 / p * x - u1 / u * x) ^ 2 +
          ((47 / 20) * (5 / 3)) / (d ^ 2 * p * u) * D * x ^ 2 := by
    dsimp only [rd, r, a, D]
    field_simp [ne_of_gt hp, ne_of_gt hu, ne_of_gt hd] <;>
      simp only [d] <;> ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

theorem exists_riccati : ∃ r r' : ℝ → ℝ, (∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' z) z) ∧
    ContinuousOn r' (Set.Icc 0 1) ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ x v j : ℝ,
      r' z * x ^ 2 + 2 * r z * x * v
        ≤ 5 / 3 * (21 - 20 * z) * j ^ 2 - 40 * x * j + 47 / 20 * (v - j) ^ 2 := by
  refine ⟨riccati, riccatiSlope, ?_, ?_, ?_⟩
  · intro z hz
    exact hasDerivAt_riccati z
      (ne_of_gt (weightDenom_pos hz)) (ne_of_gt (profile_pos hz))
  · intro z hz
    exact (riccatiSlope_continuousAt hz).continuousWithinAt
  · intro z hz x v j
    have h := algebraic_bound
      (heightFactor z) (profile z) (profileDeriv z) (profileSecond z) x v j
      (heightFactor_pos hz) (profile_pos hz)
      (by simpa only [defect, weightDenom] using defect_nonneg hz)
    simpa only [riccatiSlope, riccati, weightDeriv, weight, weightDenom,
      heightFactor] using h

end PlasmaEnergy.LinearForm
