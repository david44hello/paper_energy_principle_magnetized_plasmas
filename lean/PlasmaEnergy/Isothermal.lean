-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LongLines
public import PlasmaEnergy.Stratified
public import PlasmaEnergy.IsothermalCalculus

public section

/-!
# Corollary 6: the critical thickness of an isothermal atmosphere
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

namespace Isothermal

/-- The square of the field strength at the height `z`, divided by two, is `β` times the pressure. -/
theorem norm_field_sq {β p₁ : ℝ} (hβ : 0 < β) (hp : 0 < p₁) (z : ℝ) :
    ‖(!₂[√(2 * β * p₁) * Real.exp (-z / 2), 0, 0] : Space)‖ ^ 2 / 2 = β * (p₁ * Real.exp (-z)) := by
  have hs : √(2 * β * p₁) ^ 2 = 2 * β * p₁ := Real.sq_sqrt (by positivity)
  have he : Real.exp (-z / 2) ^ 2 = Real.exp (-z) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, hs, he]
  ring

/-- The pressure of gas that is moved from the height `a` to the height `z` in the isothermal atmosphere. -/
theorem movedPressure_eq {γ β p₁ ρ₁ : ℝ} (hp : 0 < p₁) (hρ : 0 < ρ₁) (a z : ℝ) :
    movedPressure γ ((1 + β) * p₁ / ρ₁) (fun z => p₁ * Real.exp (-z)) (fun z => ρ₁ * Real.exp (-z)) a z =
      p₁ * Real.exp (-a) * (max 0 (1 - (γ - 1) / γ * ((1 + β) * (z - a)))) ^ (γ / (γ - 1)) := by
  have he := Real.exp_pos (-a)
  have h : ρ₁ * Real.exp (-a) * ((1 + β) * p₁ / ρ₁) * (z - a) / (p₁ * Real.exp (-a)) = (1 + β) * (z - a) := by
    field_simp
  simp only [movedPressure, h]

/-- The criterion of Theorem 4 for the heights `a` and `z` depends on the difference `z - a` only. -/
theorem criterion_iff {γ β p₁ ρ₁ : ℝ} (hβ : 0 < β) (hp : 0 < p₁) (hρ : 0 < ρ₁) (a z : ℝ) :
    movedPressure γ ((1 + β) * p₁ / ρ₁) (fun z => p₁ * Real.exp (-z)) (fun z => ρ₁ * Real.exp (-z)) a z +
        ‖(!₂[√(2 * β * p₁) * Real.exp (-a / 2), 0, 0] : Space)‖ ^ 2 / 2 ≤
      p₁ * Real.exp (-z) + ‖(!₂[√(2 * β * p₁) * Real.exp (-z / 2), 0, 0] : Space)‖ ^ 2 / 2 ↔
    IsothermalCalculus.Good γ β (z - a) := by
  rw [norm_field_sq hβ hp, norm_field_sq hβ hp, movedPressure_eq hp hρ, IsothermalCalculus.Good]
  have hc : 0 < p₁ * Real.exp (-a) := mul_pos hp (Real.exp_pos _)
  have hz : Real.exp (-z) = Real.exp (-a) * Real.exp (-(z - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hz]
  constructor
  · intro h
    refine le_of_mul_le_mul_left ?_ hc
    linarith only [h]
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hc.le
    linarith only [h']

/-- The differences of two heights of the layer fill the interval from `-H` to `H`. -/
theorem forall_heights_iff {H : ℝ} (hH : 0 < H) (S : ℝ → Prop) :
    (∀ a ∈ Icc 0 H, ∀ z ∈ Icc 0 H, S (z - a)) ↔ ∀ h ∈ Icc (-H) H, S h := by
  constructor
  · intro hS h hh
    rcases le_total 0 h with h0 | h0
    · simpa using hS 0 ⟨le_rfl, hH.le⟩ h ⟨h0, hh.2⟩
    · simpa using hS (-h) ⟨by linarith, by linarith [hh.1]⟩ 0 ⟨le_rfl, hH.le⟩
  · intro hS a ha z hz
    exact hS (z - a) ⟨by linarith [ha.2, hz.1], by linarith [ha.1, hz.2]⟩

/-- The isothermal layer is an absolute minimum for all periods if and only if the criterion holds for every difference
of heights. -/
theorem isMinimum_iff_good {g : Gas} {s : ℝ → ℝ} {γ β p₁ ρ₁ H : ℝ} (hγ : 1 < γ) (hβ : 0 < β) (hp : 0 < p₁)
    (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hH : 0 < H)
    (hP : ∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsEquilibrium) :
    (∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ↔
      ∀ h ∈ Icc (-H) H, IsothermalCalculus.Good γ β h := by
  have hgr : 0 < (1 + β) * p₁ / ρ₁ := by positivity
  rw [← forall_heights_iff hH]
  constructor
  · intro hmin
    by_contra hbad
    push Not at hbad
    obtain ⟨a, ha, z, hz, hnot⟩ := hbad
    have hb : ∀ z ∈ Icc 0 H, 0 < (!₂[√(2 * β * p₁) * Real.exp (-z / 2), 0, 0] : Space) 0 ∧
        (!₂[√(2 * β * p₁) * Real.exp (-z / 2), 0, 0] : Space) 1 = 0 ∧
        (!₂[√(2 * β * p₁) * Real.exp (-z / 2), 0, 0] : Space) 2 = 0 := by
      intro z _
      refine ⟨?_, by simp, by simp⟩
      have hs : 0 < √(2 * β * p₁) := Real.sqrt_pos.mpr (by positivity)
      simpa using mul_pos hs (Real.exp_pos (-z / 2))
    obtain ⟨L, hL, hlow⟩ := stratified_exists_lower hH hγ hgr hg hP hb
      ⟨a, ha, z, hz, not_le.mp (mt (criterion_iff hβ hp hρ a z).mp hnot)⟩
    obtain ⟨X, hX, hlt⟩ := hlow L le_rfl 1 one_pos
    exact absurd (hmin L hL 1 one_pos X hX) (not_le.mpr hlt)
  · intro hgood L₀ h₀ L₁ h₁
    exact stratified_isMinimum h₀ h₁ hH hγ hgr hg (hP L₀ h₀ L₁ h₁) (fun z _ => by simp)
      fun a ha z hz => (criterion_iff hβ hp hρ a z).mpr (hgood a ha z hz)

/-- The two names of the function `U` stand for the same formula. -/
theorem isothermalU_eq (γ β h : ℝ) : isothermalU γ β h = IsothermalCalculus.U γ β h := rfl

end Isothermal

/-- **Corollary 6.** The isothermal atmosphere of thickness `H > 0` in a field of one direction, for an ideal gas with
`γ > 1` and `β`, `p₁`, `ρ₁ > 0`. The entropy `s` is any function for which the layer is an equilibrium. With
`T = log ((1 + β)/β)`, `c = (1 + β) T` and `γ₊ = c/(c - 1)` one has `c > 1` and `γ₊ > 1 + β`, and the layer is an absolute
minimum for all periods if and only if `H ≤ H_c`, where `H_c = 0` if `γ ≤ 1 + β`, `H_c` is the only zero of `U` in `(0, T)` if
`1 + β < γ < γ₊`, and `H_c = T` if `γ ≥ γ₊`. -/
theorem isothermal_isMinimum_iff {g : Gas} {s : ℝ → ℝ} {γ β p₁ ρ₁ T c H : ℝ} (hγ : 1 < γ) (hβ : 0 < β) (hp : 0 < p₁)
    (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hH : 0 < H)
    (hP : ∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsEquilibrium)
    (hT : T = Real.log ((1 + β) / β)) (hc : c = (1 + β) * T) :
    1 < c ∧ 1 + β < c / (c - 1) ∧
    (γ ≤ 1 + β → ¬∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ∧
    (1 + β < γ → γ < c / (c - 1) → ∃ Hc ∈ Ioo 0 T, (∀ h ∈ Ioo 0 T, isothermalU γ β h = 0 ↔ h = Hc) ∧
      ((∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ↔ H ≤ Hc)) ∧
    (c / (c - 1) ≤ γ → ((∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ↔ H ≤ T)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := IsothermalCalculus.critical_thickness hγ hβ hT hc
  have key := Isothermal.isMinimum_iff_good hγ hβ hp hρ hg hH hP
  refine ⟨h1, h2, fun hle hmin => ?_, fun hlo hhi => ?_, fun hle => key.trans (h5 hle H hH)⟩
  · obtain ⟨h, hh, hnot⟩ := h3 hle H hH
    exact hnot (key.mp hmin h ⟨by linarith [hh.1], hh.2.le⟩)
  · obtain ⟨Hc, hHc, hzero, hiff⟩ := h4 hlo hhi
    exact ⟨Hc, hHc, hzero, key.trans (hiff H hH)⟩

end PlasmaEnergy
