-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.StraightEnergy

public section

/-!
# The field lines of a straight field

The field is divergence-free, so its strength is constant along the lines. The lines are straight; they run from plate
to plate if the field is vertical, and they close after one period if it is horizontal.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {vert : Bool} {L₀ L₁ H : ℝ}

/-- A component of the field that vanishes on the region has the derivative zero. -/
theorem fderiv_field_apply_eq_zero (hP : P.IsBalanced) {i : Fin 3} (h : ∀ a ∈ P.region.carrier, P.field a i = 0)
    {a : Space} (ha : a ∈ P.region.carrier) (v : Space) : fderiv ℝ P.field a v i = 0 := by
  have hG := hP.region_regular
  have h1 : ContinuousOn (fun b => fderiv ℝ P.field b v i) P.region.carrier :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      (hP.smooth_field.continuousOn_fderiv.clm_apply continuousOn_const)
  have h2 : EqOn (fun b => fderiv ℝ P.field b v i) (fun _ => 0) (interior P.region.carrier) := by
    intro b hb
    have h3 : (fun x => P.field x i) =ᶠ[nhds b] fun _ => 0 := by
      filter_upwards [isOpen_interior.mem_nhds hb] with x hx using h x (interior_subset hx)
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp b
      (hP.smooth_field.differentiableAt (interior_subset hb)).hasFDerivAt
    have h5 := h4.unique ((hasFDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq h3)
    exact congrArg (fun A : Space →L[ℝ] ℝ => A v) h5
  exact h2.of_subset_closure h1 continuousOn_const interior_subset hG.closure_interior.ge ha

/-- The derivative of the field strength along the field is zero. -/
theorem fderiv_strength_eq_zero (hP : P.IsBalanced) (hS : P.IsStraight vert L₀ L₁ H) {a : Space}
    (ha : a ∈ P.region.carrier) (t : ℝ) :
    fderiv ℝ P.field a (t • axes vert ((0, 1), 0)) (if vert then 2 else 0) = 0 := by
  have h1 := hP.divergence_free a ha
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three] at h1
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left, map_one,
    one_mul] at h1
  cases vert
  · have hS' : P.IsHorizontal L₀ L₁ H := hS
    have h2 := fderiv_field_apply_eq_zero hP (i := 1) (fun b hb => (hS'.field_eq b hb).2.1) ha
    have h3 := fderiv_field_apply_eq_zero hP (i := 2) (fun b hb => (hS'.field_eq b hb).2.2) ha
    rw [h2, h3] at h1
    have h4 : axes false ((0, 1), 0) = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp [axes]
    rw [map_smul, h4]
    simpa using Or.inr h1
  · have hS' : P.IsVertical L₀ L₁ H := hS
    have h2 := fderiv_field_apply_eq_zero hP (i := 0) (fun b hb => (hS'.field_eq b hb).1) ha
    have h3 := fderiv_field_apply_eq_zero hP (i := 1) (fun b hb => (hS'.field_eq b hb).2.1) ha
    rw [h2, h3] at h1
    have h4 : axes true ((0, 1), 0) = EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp [axes]
    rw [map_smul, h4]
    simpa using Or.inr h1

/-- The field strength is constant along the lines. -/
theorem strength_eq_of_line (hP : P.IsBalanced) (hS : P.IsStraight vert L₀ L₁ H) {a : Space} {r : ℝ}
    (ha : a ∈ P.region.carrier) (hb : a + r • axes vert ((0, 1), 0) ∈ P.region.carrier) :
    P.strength vert (a + r • axes vert ((0, 1), 0)) = P.strength vert a := by
  have hconv : Convex ℝ P.region.carrier := by rw [hS.region_eq]; exact convex_layer
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + (t * r) • axes vert ((0, 1), 0) ∈ P.region.carrier := by
    intro t ht
    have := hconv.add_smul_mem ha hb ht
    rwa [smul_smul] at this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => P.field (a + (t * r) • axes vert ((0, 1), 0))
      (if vert then 2 else 0)) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => a + (t * r) • axes vert ((0, 1), 0)) (r • axes vert ((0, 1), 0)) t := by
      simpa using (((hasDerivAt_id t).mul_const r).smul_const (axes vert ((0, 1), 0))).const_add a
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (if vert then (2 : Fin 3) else 0) : Space →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt t ((hP.smooth_field.differentiableAt (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1)
    have h3 := fderiv_strength_eq_zero hP hS (hmem t ht) r
    exact h2.congr_deriv h3
  have h4 := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (by simp)
  simp only [one_mul, zero_mul, zero_smul, add_zero] at h4
  cases vert <;> exact h4

/-- Every point of the layer lies on a field line. -/
theorem exists_line_of_straight (h₀ : 0 < L₀) (hH : 0 < H) (hP : P.IsBalanced) (hS : P.IsStraight vert L₀ L₁ H)
    {a : Space} (ha : a ∈ P.region.carrier) : ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T := by
  have hR := hS.region_eq
  obtain ⟨hB, hb⟩ := hS.field_eq ha
  set b := P.strength vert a with hbdef
  have hfield : ∀ r, a + r • axes vert ((0, 1), 0) ∈ P.region.carrier →
      P.field (a + r • axes vert ((0, 1), 0)) = b • axes vert ((0, 1), 0) := fun r hr => by
    rw [(hS.field_eq hr).1, strength_eq_of_line hP hS ha hr]
  have hderiv : ∀ (r₀ t : ℝ), HasDerivAt (fun t : ℝ => a + (r₀ + b * t) • axes vert ((0, 1), 0))
      (b • axes vert ((0, 1), 0)) t := fun r₀ t => by
    simpa using ((((hasDerivAt_id t).const_mul b).const_add r₀).smul_const (axes vert ((0, 1), 0))).const_add a
  cases vert
  · have e1 : axes false ((0, 1), 0) = !₂[1, 0, 0] := by ext i; fin_cases i <;> simp [axes]
    have ha' : 0 ≤ a 2 ∧ a 2 ≤ H := by rw [hR] at ha; exact ha
    have hmem : ∀ r : ℝ, a + r • axes false ((0, 1), 0) ∈ P.region.carrier := fun r => by
      rw [hR, e1]
      show 0 ≤ (a + r • (!₂[1, 0, 0] : Space)) 2 ∧ (a + r • (!₂[1, 0, 0] : Space)) 2 ≤ H
      simpa using ha'
    have hheld : P.region.held = ∅ := by rw [hR]; rfl
    refine ⟨fun t => a + (0 + b * t) • axes false ((0, 1), 0), L₀ / b, ⟨div_pos h₀ hb, fun t _ => hmem _, fun t _ => ?_,
      fun t _ => by rw [hheld]; exact notMem_empty _, Or.inr ⟨by rw [hheld]; exact notMem_empty _, ?_, fun t ht => ?_⟩⟩,
      0, ⟨le_rfl, (div_pos h₀ hb).le⟩, by simp⟩
    · rw [hfield _ (hmem _)]; exact (hderiv 0 t).hasDerivWithinAt
    · rw [hR, e1]
      refine mem_layer_periods.2 ⟨1, 0, ?_⟩
      ext i; fin_cases i <;> simp
      field_simp
    · rw [hR, e1]
      intro h
      obtain ⟨m, n, hmn⟩ := mem_layer_periods.1 h
      have h0 := congrArg (fun x : Space => x 0) hmn
      simp at h0
      have h1 : 0 < b * t := mul_pos hb ht.1
      have h2 : b * t < L₀ := by have := (lt_div_iff₀ hb).1 ht.2; linarith
      rw [h0] at h1 h2
      have h3 : (0 : ℝ) < m := pos_of_mul_pos_left h1 h₀.le
      have h4 : (m : ℝ) < 1 := by nlinarith
      have h5 : (0 : ℤ) < m := by exact_mod_cast h3
      have h6 : m < (1 : ℤ) := by exact_mod_cast h4
      omega
  · have e1 : axes true ((0, 1), 0) = !₂[0, 0, 1] := by ext i; fin_cases i <;> simp [axes]
    have ha' : 0 ≤ a 2 ∧ a 2 ≤ H := by rw [hR] at ha; exact ha
    have hz : ∀ r : ℝ, (a + r • axes true ((0, 1), 0)) 2 = a 2 + r := fun r => by rw [e1]; simp
    have hmem : ∀ r : ℝ, 0 ≤ a 2 + r → a 2 + r ≤ H → a + r • axes true ((0, 1), 0) ∈ P.region.carrier :=
      fun r h1 h2 => by
        rw [hR]
        show 0 ≤ (a + r • axes true ((0, 1), 0)) 2 ∧ (a + r • axes true ((0, 1), 0)) 2 ≤ H
        rw [hz]; exact ⟨h1, h2⟩
    have hheld : ∀ x : Space, x ∈ P.region.held ↔ x 2 = 0 ∨ x 2 = H := fun x => by rw [hR]; exact Iff.rfl
    have ht' : ∀ t ∈ Icc 0 (H / b), 0 ≤ b * t ∧ b * t ≤ H := fun t ht =>
      ⟨mul_nonneg hb.le ht.1, by have := (le_div_iff₀ hb).1 ht.2; linarith⟩
    have hm : ∀ t ∈ Icc 0 (H / b), a + (-a 2 + b * t) • axes true ((0, 1), 0) ∈ P.region.carrier := fun t ht =>
      hmem _ (by linarith [(ht' t ht).1]) (by linarith [(ht' t ht).2])
    refine ⟨fun t => a + (-a 2 + b * t) • axes true ((0, 1), 0), H / b, ⟨div_pos hH hb, hm, fun t ht => ?_,
      fun t ht h => ?_, Or.inl ⟨?_, ?_⟩⟩, a 2 / b, ⟨div_nonneg ha'.1 hb.le, by gcongr; exact ha'.2⟩, ?_⟩
    · rw [hfield _ (hm t ht)]; exact (hderiv _ t).hasDerivWithinAt
    · rw [hheld, hz] at h
      have h1 : 0 < b * t := mul_pos hb ht.1
      have h2 : b * t < H := by have := (lt_div_iff₀ hb).1 ht.2; linarith
      rcases h with h | h <;> linarith
    · rw [hheld, hz]; left; simp
    · rw [hheld, hz]; right; field_simp; ring
    · simp only
      rw [mul_div_cancel₀ _ hb.ne']
      simp

/-- Every point of the layer lies on a field line that closes or runs from plate to plate. -/
theorem linesClose_of_straight (h₀ : 0 < L₀) (hH : 0 < H) (hP : P.IsBalanced) (hS : P.IsStraight vert L₀ L₁ H) :
    P.LinesClose :=
  (ae_restrict_mem hP.region_regular.measurableSet_carrier).mono fun _ ha =>
    exists_line_of_straight h₀ hH hP hS ha

end PlasmaEnergy
