-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Certificate

public section

/-!
# The pointwise inequality of Proposition 10

The inequality (28) of Lemma 9 for the layer of Proposition 8 and the function `S = s (z - Z) + Δ² K`, for all
heights in `[0, 1]`, all slopes `v`, all `J > 0`, and all `s = B² ≥ 13/2`.
-/

namespace PlasmaEnergy

open Certificate

/-- The weighted inequality between the arithmetic and the geometric mean, in the form that is used below. -/
theorem five_mul_le {A C R : ℝ} (hA : 0 < A) (hC : 0 < C) (h : R ^ 5 ≤ A ^ 3 * C ^ 2) : 5 * R ≤ 3 * A + 2 * C := by
  by_contra hlt
  push Not at hlt
  have h1 : (3 * A + 2 * C) ^ 5 < (5 * R) ^ 5 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have h2 : (3 * A + 2 * C) ^ 5 - 3125 * (A ^ 3 * C ^ 2)
      = (A - C) ^ 2 * (243 * A ^ 3 + 1296 * A ^ 2 * C + 304 * A * C ^ 2 + 32 * C ^ 3) := by ring
  have h3 : 0 ≤ (A - C) ^ 2 * (243 * A ^ 3 + 1296 * A ^ 2 * C + 304 * A * C ^ 2 + 32 * C ^ 3) := by positivity
  have h4 : (5 * R) ^ 5 = 3125 * R ^ 5 := by ring
  linarith

/-- Inequality (28) for `S = s (z - Z) + Δ² K`, with `y = 1 - z`, `Y = 1 - Z` and `Δ = y - Y`. -/
theorem calibration {y Y v J s : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (hJ : 0 < J)
    (hs : 13 / 2 ≤ s) :
    0 ≤ 3 / 2 * (1 + 20 * y) * (J ^ (1 - 5 / 3 : ℝ) - 1) + 20 * (y - Y) + s / 2 * (v ^ 2 / J - 1)
      + (1 + 20 * Y + s / 2) * J - (1 + 20 * y + s / 2)
      + (s - 2 * (y - Y) * K y Y + (y - Y) ^ 2 * Kz y Y)
      + v * (-s + (y - Y) * (2 * K y Y + (y - Y) * KZ y Y)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * K y Y + (y - Y) * KZ y Y := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 / 5 * (2 * K y Y - 20 - (y - Y) * Kz y Y) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + 20 * y + (y - Y) * (q - 20 - (y - Y) * q ^ 2 / 13) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := certificate hy hy1 hY hY1 hq ha hQ
  obtain ⟨j, hj⟩ : ∃ j, j = J ^ (1 - 5 / 3 : ℝ) := ⟨_, rfl⟩
  have hj0 : 0 < j := hj ▸ Real.rpow_pos_of_pos hJ _
  have hj1 : j ^ 3 * J ^ 2 = 1 := by
    rw [hj, ← Real.rpow_natCast (J ^ (1 - 5 / 3 : ℝ)) 3, ← Real.rpow_mul hJ.le, ← Real.rpow_natCast J 2,
      ← Real.rpow_add hJ]
    norm_num
  rw [← hj, ← hq]
  have hT : 0 < 1 + 20 * y := by positivity
  have h3 : 5 * (1 + 20 * y + (y - Y) * a) ≤ 3 * ((1 + 20 * y) * j) + 2 * (Q * J) := by
    refine five_mul_le (by positivity) (mul_pos (by linarith) hJ) (h2.trans (le_of_eq ?_))
    calc (1 + 20 * y) ^ 3 * Q ^ 2 = (1 + 20 * y) ^ 3 * Q ^ 2 * (j ^ 3 * J ^ 2) := by rw [hj1, mul_one]
      _ = ((1 + 20 * y) * j) ^ 3 * (Q * J) ^ 2 := by ring
  have h4 : 0 ≤ (s - 13 / 2) * ((v - J) ^ 2 / (2 * J)) := mul_nonneg (by linarith) (by positivity)
  have h5 : 0 ≤ 13 / 4 * (v - J * (1 - 2 / 13 * ((y - Y) * q))) ^ 2 / J := by positivity
  have h6 : 3 / 2 * (1 + 20 * y) * (j - 1) + 20 * (y - Y) + s / 2 * (v ^ 2 / J - 1)
      + (1 + 20 * Y + s / 2) * J - (1 + 20 * y + s / 2) + (s - 2 * (y - Y) * K y Y + (y - Y) ^ 2 * Kz y Y)
      + v * (-s + (y - Y) * q)
      = (s - 13 / 2) * ((v - J) ^ 2 / (2 * J)) + 13 / 4 * (v - J * (1 - 2 / 13 * ((y - Y) * q))) ^ 2 / J
        + (3 * ((1 + 20 * y) * j) + 2 * (Q * J) - 5 * (1 + 20 * y + (y - Y) * a)) / 2 := by
    rw [hQ, ha]; field_simp; ring
  rw [h6]
  linarith

end PlasmaEnergy
