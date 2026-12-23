-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LocalMotion
public import PlasmaEnergy.LocalIntegral

@[expose] public section

/-!
# The energy of a local family of maps in a straight field
-/

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace PlasmaEnergy

/-- A straight field: vertical between plates that hold the lines, or horizontal in a periodic layer. -/
def Plasma.IsStraight (P : Plasma) (vert : Bool) (L₀ L₁ H : ℝ) : Prop :=
  if vert then P.IsVertical L₀ L₁ H else P.IsHorizontal L₀ L₁ H

/-- The strength of a straight field. -/
def Plasma.strength (P : Plasma) (vert : Bool) (a : Space) : ℝ := if vert then P.field a 2 else P.field a 0

/-- The function `w` along a map `F` that is given in the coordinates. -/
def localW (P : Plasma) (vert : Bool) (y₀ : ℝ) (F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  P.w (place vert y₀ p) (place vert y₀ (F p))
    (axes vert (P.strength vert (place vert y₀ p) • fderiv ℝ F p ((0, 1), 0))) (fderiv ℝ F p).det

/-- The range of the coordinate `q` across the field. -/
def crossRange (vert : Bool) (L₀ H q₀ : ℝ) : Set ℝ := if vert then Icc (q₀ - L₀ / 2) (q₀ + L₀ / 2) else Icc 0 H

/-- The range of the coordinate `l` along the field. -/
def alongRange (vert : Bool) (L₀ H : ℝ) : Set ℝ := if vert then Icc 0 H else Icc 0 L₀

variable {P : Plasma} {vert : Bool} {L₀ L₁ H : ℝ}

theorem Plasma.IsStraight.region_eq (hS : P.IsStraight vert L₀ L₁ H) : P.region = straightLayer vert L₀ L₁ H := by
  cases vert
  · exact Plasma.IsHorizontal.region_eq hS
  · exact Plasma.IsVertical.region_eq hS

theorem Plasma.IsStraight.height_eq (hS : P.IsStraight vert L₀ L₁ H) {a b : Space} (ha : a ∈ P.region.carrier)
    (hb : b ∈ P.region.carrier) (h : a 2 = b 2) :
    P.totalPressure a = P.totalPressure b ∧ P.density a = P.density b ∧ P.potential a = P.potential b := by
  cases vert
  · have hS' : P.IsHorizontal L₀ L₁ H := hS
    exact ⟨hS'.totalPressure a ha b hb h, hS'.density a ha b hb h, hS'.potential a ha b hb h⟩
  · have hS' : P.IsVertical L₀ L₁ H := hS
    exact ⟨hS'.totalPressure a ha b hb h, hS'.density a ha b hb h, hS'.potential a ha b hb h⟩

/-- The field has the direction of the coordinate `l`, and its strength is positive. -/
theorem Plasma.IsStraight.field_eq (hS : P.IsStraight vert L₀ L₁ H) {a : Space} (ha : a ∈ P.region.carrier) :
    P.field a = P.strength vert a • axes vert ((0, 1), 0) ∧ 0 < P.strength vert a := by
  cases vert
  · obtain ⟨h1, h2, h3⟩ := Plasma.IsHorizontal.field_eq hS a ha
    refine ⟨?_, h1⟩
    ext i; fin_cases i <;> simp [axes, Plasma.strength, h2, h3]
  · obtain ⟨h1, h2, h3⟩ := Plasma.IsVertical.field_eq hS a ha
    refine ⟨?_, h3⟩
    ext i; fin_cases i <;> simp [axes, Plasma.strength, h1, h2]

theorem coords_axes (vert : Bool) (p : (ℝ × ℝ) × ℝ) : coords vert (axes vert p) = p := by
  cases vert <;> rfl

theorem axes_coords (vert : Bool) (a : Space) : axes vert (coords vert a) = a := by
  cases vert <;> ext i <;> fin_cases i <;> rfl

/-- The determinant does not depend on the coordinates. -/
theorem det_axes_comp (vert : Bool) (A : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) :
    ((axes vert).comp (A.comp (coords vert))).det = A.det := by
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] Space :=
    LinearEquiv.ofLinear (axes vert : _ →ₗ[ℝ] _) (coords vert : _ →ₗ[ℝ] _)
      (by ext a : 1; exact axes_coords vert a) (LinearMap.ext fun p => coords_axes vert p)
  exact LinearMap.det_conj (A : _ →ₗ[ℝ] _) e

theorem place_mem_iff {y₀ : ℝ} {p : (ℝ × ℝ) × ℝ} :
    place vert y₀ p ∈ (straightLayer vert L₀ L₁ H).carrier ↔ height vert p.1 ∈ Icc 0 H := by
  cases vert <;> exact Iff.rfl

theorem place_height {y₀ : ℝ} {p : (ℝ × ℝ) × ℝ} : place vert y₀ p 2 = height vert p.1 := by
  cases vert <;> rfl

/-- The energy change of the maps that belong to a local family is the integral of `localW`. -/
theorem IsLocalMotion.exists_energy {y₁ : ℝ} {F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hP : P.IsEquilibrium)
    (hS : P.IsStraight vert L₀ L₁ H) (hF : IsLocalMotion vert L₀ H y₁ F) (h₀ : 0 < L₀) (hy₁ : 0 < y₁)
    (hy : 2 * y₁ < L₁) (hH : 0 < H) (q₀ y₀ : ℝ) :
    ∃ Y, P.region.IsMotion Y ∧ ∀ t ∈ Icc (0 : ℝ) 1, P.energy (Y t) - P.energy id =
      ∫ q in crossRange vert L₀ H q₀, ∫ y in Icc (-(L₁ / 2)) (L₁ / 2), ∫ l in alongRange vert L₀ H,
        localW P vert y₀ (F t) ((q, l), y) := by
  have h₁ : 0 < L₁ := by linarith
  obtain ⟨Y, hY, hYF⟩ := hF.exists_motion h₀ hy₁ hy hH y₀
  have hR := hS.region_eq
  rw [← hR] at hY
  refine ⟨Y, hY, fun t ht => ?_⟩
  have hm := hY.isPlasmaMap t ht
  have hb : Bornology.IsBounded P.region.cell := by
    rw [hR]
    exact isBounded_layer_cell
  have hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods,
      P.w (a + p) (Y t (a + p)) (fderiv ℝ (Y t) (a + p) (P.field (a + p))) (fderiv ℝ (Y t) (a + p)).det
        = P.w a (Y t a) (fderiv ℝ (Y t) a (P.field a)) (fderiv ℝ (Y t) a).det := hP.w_map_periodic hm
  have hc := hP.continuousOn_w hm
  rw [hP.energy_sub_energy_id hb hm]
  have h1 := integral_cell_eq vert h₀ h₁ hH q₀ y₀ (f := fun a => P.w a (Y t a) (fderiv ℝ (Y t) a (P.field a))
    (fderiv ℝ (Y t) a).det) (by rw [← hR]; exact hc) (by rw [← hR]; exact hper)
  rw [hR, h1]
  refine setIntegral_congr_fun (by split_ifs <;> exact measurableSet_Icc) fun q hq => ?_
  have h2 : (Ioo (-(L₁ / 2)) (L₁ / 2) : Set ℝ) =ᵐ[volume] Icc (-(L₁ / 2)) (L₁ / 2) := Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set h2, ← setIntegral_congr_set h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy' => ?_
  refine setIntegral_congr_fun (by split_ifs <;> exact measurableSet_Icc) fun l hl => ?_
  obtain ⟨h3, h4⟩ := hYF t ((q, l), y) (abs_lt.2 hy')
  have hmem : place vert y₀ ((q, l), y) ∈ P.region.carrier := by
    rw [hR, place_mem_iff]
    cases vert
    · exact hq
    · exact hl
  simp only [localW, h3, h4, det_axes_comp]
  congr 1
  rw [(hS.field_eq hmem).1]
  simp only [ContinuousLinearMap.comp_apply, map_smul, coords_axes]

end PlasmaEnergy
