-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# The smallest energy of a thin tube at a given place, for an ideal gas

`J > 0` is the change of volume, `p > 0` the pressure, `Q` the pressure that is available at the new place, and `σ` the
work against the other forces.
-/

namespace PlasmaEnergy.Enthalpy

/-- If `Q` is at least `p [1 + (γ-1)/γ σ/p]_+^(γ/(γ-1))`, the energy is non-negative for every `J > 0`. -/
theorem tube_nonneg {γ p Q σ J : ℝ} (hγ : 1 < γ) (hp : 0 < p) (hJ : 0 < J)
    (h : p * (max 0 (1 + (γ - 1) / γ * (σ / p))) ^ (γ / (γ - 1)) ≤ Q) :
    0 ≤ p * (J ^ (1 - γ) - 1) / (γ - 1) + Q * J - p - σ := by
  have hg : 0 < γ := lt_trans zero_lt_one hγ
  have hd : 0 < γ - 1 := sub_pos.mpr hγ
  have hg0 : γ ≠ 0 := ne_of_gt hg
  have hd0 : γ - 1 ≠ 0 := ne_of_gt hd
  have hp0 : p ≠ 0 := ne_of_gt hp
  let E : ℝ := max 0 (1 + (γ - 1) / γ * (σ / p))
  have hE : 0 ≤ E := le_max_left _ _
  have hElower : 1 + (γ - 1) / γ * (σ / p) ≤ E := le_max_right _ _
  have hQ : p * E ^ (γ / (γ - 1)) ≤ Q := h
  have hweights : 1 / γ + (γ - 1) / γ = 1 := by
    field_simp [hg0] <;> ring
  have hcancel : γ / (γ - 1) * ((γ - 1) / γ) = 1 := by
    field_simp [hg0, hd0] <;> ring
  have hzero : (1 - γ) * (1 / γ) + (γ - 1) / γ = 0 := by
    ring
  have hproduct :
      (J ^ (1 - γ)) ^ (1 / γ) *
          (E ^ (γ / (γ - 1)) * J) ^ ((γ - 1) / γ) = E := by
    rw [← Real.rpow_mul hJ.le,
      Real.mul_rpow (Real.rpow_nonneg hE _) hJ.le,
      ← Real.rpow_mul hE, hcancel, Real.rpow_one]
    calc
      J ^ ((1 - γ) * (1 / γ)) * (E * J ^ ((γ - 1) / γ)) =
          E * (J ^ ((1 - γ) * (1 / γ)) * J ^ ((γ - 1) / γ)) := by
            ring
      _ = E * J ^ ((1 - γ) * (1 / γ) + (γ - 1) / γ) := by
        rw [Real.rpow_add hJ]
      _ = E := by
        rw [hzero, Real.rpow_zero, mul_one]
  have hmean :
      (J ^ (1 - γ)) ^ (1 / γ) *
          (E ^ (γ / (γ - 1)) * J) ^ ((γ - 1) / γ) ≤
        (1 / γ) * J ^ (1 - γ) +
          ((γ - 1) / γ) * (E ^ (γ / (γ - 1)) * J) := by
    apply Real.geom_mean_le_arith_mean2_weighted <;>
      first
      | positivity
      | exact hweights
  rw [hproduct] at hmean
  have hC : 0 < p * γ / (γ - 1) := div_pos (mul_pos hp hg) hd
  have hscaled :
      p * γ / (γ - 1) * E ≤
        p * J ^ (1 - γ) / (γ - 1) + p * E ^ (γ / (γ - 1)) * J := by
    calc
      p * γ / (γ - 1) * E ≤
          p * γ / (γ - 1) *
            ((1 / γ) * J ^ (1 - γ) +
              ((γ - 1) / γ) * (E ^ (γ / (γ - 1)) * J)) :=
        mul_le_mul_of_nonneg_left hmean hC.le
      _ = p * J ^ (1 - γ) / (γ - 1) +
          p * E ^ (γ / (γ - 1)) * J := by
        field_simp [hg0, hd0] <;> ring
  have hQJ : p * E ^ (γ / (γ - 1)) * J ≤ Q * J :=
    mul_le_mul_of_nonneg_right hQ hJ.le
  have hwork : p * γ / (γ - 1) + σ ≤ p * γ / (γ - 1) * E := by
    calc
      p * γ / (γ - 1) + σ =
          p * γ / (γ - 1) * (1 + (γ - 1) / γ * (σ / p)) := by
        field_simp [hg0, hd0, hp0] <;> ring
      _ ≤ p * γ / (γ - 1) * E :=
        mul_le_mul_of_nonneg_left hElower hC.le
  have htotal :
      p * γ / (γ - 1) + σ ≤ p * J ^ (1 - γ) / (γ - 1) + Q * J := by
    calc
      p * γ / (γ - 1) + σ ≤ p * γ / (γ - 1) * E := hwork
      _ ≤ p * J ^ (1 - γ) / (γ - 1) +
          p * E ^ (γ / (γ - 1)) * J := hscaled
      _ ≤ p * J ^ (1 - γ) / (γ - 1) + Q * J := by
        linarith only [hQJ]
  calc
    0 ≤ (p * J ^ (1 - γ) / (γ - 1) + Q * J) -
        (p * γ / (γ - 1) + σ) := sub_nonneg.mpr htotal
    _ = p * (J ^ (1 - γ) - 1) / (γ - 1) + Q * J - p - σ := by
      field_simp [hd0] <;> ring

private theorem tube_neg_of_pos {γ p Q σ : ℝ} (hγ : 1 < γ) (hp : 0 < p)
    (hQ : 0 < Q)
    (h : Q < p * (max 0 (1 + (γ - 1) / γ * (σ / p))) ^ (γ / (γ - 1))) :
    ∃ J > 0, p * (J ^ (1 - γ) - 1) / (γ - 1) + Q * J - p - σ < 0 := by
  have hg : 0 < γ := lt_trans zero_lt_one hγ
  have hd : 0 < γ - 1 := sub_pos.mpr hγ
  have hg0 : γ ≠ 0 := ne_of_gt hg
  have hd0 : γ - 1 ≠ 0 := ne_of_gt hd
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hexppos : 0 < γ / (γ - 1) := div_pos hg hd
  let E : ℝ := max 0 (1 + (γ - 1) / γ * (σ / p))
  have hE : 0 ≤ E := le_max_left _ _
  have hbound : Q < p * E ^ (γ / (γ - 1)) := h
  have hraw : 0 < 1 + (γ - 1) / γ * (σ / p) := by
    by_contra hraw
    have hEz : E = 0 := max_eq_left (le_of_not_gt hraw)
    have hpowzero : E ^ (γ / (γ - 1)) = 0 := by
      rw [hEz, Real.zero_rpow (ne_of_gt hexppos)]
    have hQneg : Q < 0 := by
      simpa only [hpowzero, mul_zero] using hbound
    exact (not_lt_of_ge hQ.le) hQneg
  have hEeq : E = 1 + (γ - 1) / γ * (σ / p) := max_eq_right hraw.le
  let x : ℝ := Q / p
  have hx : 0 < x := div_pos hQ hp
  have hx_lt : x < E ^ (γ / (γ - 1)) := by
    change Q / p < E ^ (γ / (γ - 1))
    apply (div_lt_iff₀ hp).2
    simpa only [mul_comm] using hbound
  have hcancel : γ / (γ - 1) * ((γ - 1) / γ) = 1 := by
    field_simp [hg0, hd0] <;> ring
  have hsmall : x ^ ((γ - 1) / γ) < E := by
    calc
      x ^ ((γ - 1) / γ) <
          (E ^ (γ / (γ - 1))) ^ ((γ - 1) / γ) :=
        Real.rpow_lt_rpow hx.le hx_lt (div_pos hd hg)
      _ = E := by
        rw [← Real.rpow_mul hE, hcancel, Real.rpow_one]
  let J : ℝ := x ^ (-(1 / γ))
  have hJ : 0 < J := Real.rpow_pos_of_pos hx _
  have hJpow : J ^ (1 - γ) = x ^ ((γ - 1) / γ) := by
    dsimp only [J]
    rw [← Real.rpow_mul hx.le]
    congr 1 <;> ring
  have hQx : Q = p * x := by
    dsimp only [x]
    field_simp [hp0] <;> ring
  have hexponent : (1 : ℝ) + -(1 / γ) = (γ - 1) / γ := by
    field_simp [hg0] <;> ring
  have hQJ : Q * J = p * x ^ ((γ - 1) / γ) := by
    calc
      Q * J = p * (x ^ (1 : ℝ) * x ^ (-(1 / γ))) := by
        rw [Real.rpow_one]
        change Q * x ^ (-(1 / γ)) = p * (x * x ^ (-(1 / γ)))
        rw [hQx]
        ring
      _ = p * x ^ ((1 : ℝ) + -(1 / γ)) := by
        rw [Real.rpow_add hx]
      _ = p * x ^ ((γ - 1) / γ) := by
        rw [hexponent]
  refine ⟨J, hJ, ?_⟩
  have hC : 0 < p * γ / (γ - 1) := div_pos (mul_pos hp hg) hd
  have hidentity :
      p * (J ^ (1 - γ) - 1) / (γ - 1) + Q * J - p - σ =
        p * γ / (γ - 1) * (x ^ ((γ - 1) / γ) - E) := by
    rw [hJpow, hQJ, hEeq]
    field_simp [hg0, hd0, hp0] <;> ring
  rw [hidentity]
  exact mul_neg_of_pos_of_neg hC (sub_neg.mpr hsmall)

/-- If `Q` is smaller than this number, the energy is negative for some `J > 0`. -/
theorem tube_neg {γ p Q σ : ℝ} (hγ : 1 < γ) (hp : 0 < p)
    (h : Q < p * (max 0 (1 + (γ - 1) / γ * (σ / p))) ^ (γ / (γ - 1))) :
    ∃ J > 0, p * (J ^ (1 - γ) - 1) / (γ - 1) + Q * J - p - σ < 0 := by
  have hd : 0 < γ - 1 := sub_pos.mpr hγ
  by_cases hQneg : Q < 0
  · let J : ℝ := 1 + (|p + σ| + 1) / (-Q)
    have hJone : 1 ≤ J := by
      dsimp only [J]
      have hfrac : 0 ≤ (|p + σ| + 1) / (-Q) :=
        div_nonneg (by positivity) (le_of_lt (neg_pos.mpr hQneg))
      linarith only [hfrac]
    have hJ : 0 < J := lt_of_lt_of_le zero_lt_one hJone
    have hpow : J ^ (1 - γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hJone (by linarith only [hγ])
    have hfirst : p * (J ^ (1 - γ) - 1) / (γ - 1) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hpow)
      · exact hd.le
    have hprod : Q * J = Q - |p + σ| - 1 := by
      dsimp only [J]
      field_simp [ne_of_lt hQneg] <;> ring
    refine ⟨J, hJ, ?_⟩
    rw [hprod]
    have habs : -(p + σ) ≤ |p + σ| := neg_le_abs (p + σ)
    linarith only [hfirst, hQneg, habs]
  · have hQnonneg : 0 ≤ Q := le_of_not_gt hQneg
    let A : ℝ :=
      p * (max 0 (1 + (γ - 1) / γ * (σ / p))) ^ (γ / (γ - 1))
    have hQA : Q < A := h
    let q : ℝ := (Q + A) / 2
    have hqpos : 0 < q := by
      dsimp only [q]
      linarith only [hQnonneg, hQA]
    have hqA : q < A := by
      dsimp only [q]
      linarith only [hQA]
    have hQq : Q ≤ q := by
      dsimp only [q]
      linarith only [hQA]
    have hqbound :
        q < p * (max 0 (1 + (γ - 1) / γ * (σ / p))) ^ (γ / (γ - 1)) := hqA
    obtain ⟨J, hJ, hnegative⟩ := tube_neg_of_pos hγ hp hqpos hqbound
    refine ⟨J, hJ, ?_⟩
    have hmono : Q * J ≤ q * J :=
      mul_le_mul_of_nonneg_right hQq hJ.le
    linarith only [hnegative, hmono]

end PlasmaEnergy.Enthalpy
