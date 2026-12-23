-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Volume

public section

/-!
# Lemma 1: the energy change of an admissible map

If the cell is bounded, every function that is continuous on the closed region is integrable over the cell.
The terms with the total pressure add nothing, by the change of variables.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {G : Region} {P : Plasma}

/-- A function that is continuous on the closed region is integrable over a bounded cell. -/
theorem Region.IsRegular.integrableOn_cell {F : Type*} [NormedAddCommGroup F] (hG : G.IsRegular)
    (hb : Bornology.IsBounded G.cell) {f : Space → F} (hf : ContinuousOn f G.carrier) : IntegrableOn f G.cell := by
  have h1 : closure G.cell ⊆ G.carrier := closure_minimal hG.cell_subset hG.isClosed
  exact ((hf.mono h1).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

namespace SmoothUpTo

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E}
  {f : E → F}

theorem continuousOn (h : SmoothUpTo D f) : ContinuousOn f D := fun _ ha =>
  (h.contDiffAt ha).continuousAt.continuousWithinAt

theorem differentiableAt (h : SmoothUpTo D f) {a : E} (ha : a ∈ D) : DifferentiableAt ℝ f a :=
  (h.contDiffAt ha).differentiableAt (by simp)

theorem continuousOn_fderiv (h : SmoothUpTo D f) : ContinuousOn (fderiv ℝ f) D := fun _ ha =>
  ((h.contDiffAt ha).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt

end SmoothUpTo

/-- The Jacobian determinant of a map of the plasma is continuous on the closed region. -/
theorem Region.IsPlasmaMap.continuousOn_det {X : Space → Space} (hX : G.IsPlasmaMap X) :
    ContinuousOn (fun a => (fderiv ℝ X a).det) G.carrier :=
  ContinuousLinearMap.continuous_det.comp_continuousOn hX.smooth.continuousOn_fderiv

/-- The identity is a map of the plasma. -/
theorem Region.isPlasmaMap_id (G : Region) : G.IsPlasmaMap id where
  smooth := contDiff_id.smoothUpTo _
  bijOn := bijOn_id _
  det_pos := fun a _ => by simp [ContinuousLinearMap.det]
  periodic := fun _ _ _ _ => rfl
  held := fun _ _ => rfl

/-- The identity is admissible. -/
theorem Region.isAdmissible_id (G : Region) : G.IsAdmissible id :=
  ⟨G.isPlasmaMap_id, fun _ => id, ⟨contDiff_snd.smoothUpTo _, fun _ _ => G.isPlasmaMap_id, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩

namespace Plasma

theorem IsBalanced.continuousOn_totalPressure (hP : P.IsBalanced) :
    ContinuousOn P.totalPressure P.region.carrier :=
  hP.smooth_pressure.continuousOn.add ((hP.smooth_field.continuousOn.norm.pow 2).div_const 2)

theorem IsBalanced.totalPressure_add (hP : P.IsBalanced) :
    ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, P.totalPressure (a + p) = P.totalPressure a := by
  intro a ha p hp
  obtain ⟨h1, h2, -⟩ := hP.periodic a ha p hp
  simp only [totalPressure, h1, h2]

/-- The internal energy after a change of volume by the factor `J` is continuous on the closed region. -/
theorem IsEquilibrium.continuousOn_gas (hP : P.IsEquilibrium) {J : Space → ℝ}
    (hJ : ContinuousOn J P.region.carrier) (hJ0 : ∀ a ∈ P.region.carrier, 0 < J a) :
    ContinuousOn (fun a => P.gas.energy (J a / P.density a) (P.entropy a)) P.region.carrier := by
  have h1 : ContinuousOn (fun a => (J a / P.density a, P.entropy a)) P.region.carrier :=
    (hJ.div hP.smooth_density.continuousOn fun a ha => (hP.density_pos a ha).ne').prodMk
      hP.smooth_entropy.continuousOn
  exact hP.gas_regular.contDiffOn.continuousOn.comp h1 fun a ha =>
    ⟨div_pos (hJ0 a ha) (hP.density_pos a ha), mem_univ _⟩

/-- The energy density of a map of the plasma is continuous on the closed region. -/
theorem IsEquilibrium.continuousOn_energyDensity (hP : P.IsEquilibrium) {X : Space → Space}
    (hX : P.region.IsPlasmaMap X) : ContinuousOn (P.energyDensity X) P.region.carrier := by
  have h1 := hP.continuousOn_gas hX.continuousOn_det hX.det_pos
  have h2 : ContinuousOn (fun a => P.potential (X a)) P.region.carrier :=
    hP.smooth_potential.continuousOn.comp hX.smooth.continuousOn hX.bijOn.mapsTo
  have h3 := (hX.smooth.continuousOn_fderiv.clm_apply hP.smooth_field.continuousOn).norm.pow 2
  exact ((hP.smooth_density.continuousOn.mul h1).add (hP.smooth_density.continuousOn.mul h2)).add
    (h3.div (continuousOn_const.mul hX.continuousOn_det) fun a ha => (mul_pos two_pos (hX.det_pos a ha)).ne')

/-- The integrand of Lemma 1 is the change of the energy density and of the total pressure. -/
theorem w_map_eq {X : Space → Space} {a : Space} (hJ : 0 < (fderiv ℝ X a).det) :
    P.w a (X a) (fderiv ℝ X a (P.field a)) (fderiv ℝ X a).det = P.energyDensity X a - P.energyDensity id a
      + (P.totalPressure (X a) * (fderiv ℝ X a).det - P.totalPressure a) := by
  have h1 : (ContinuousLinearMap.id ℝ Space).det = 1 := by simp [ContinuousLinearMap.det]
  simp only [w, energyDensity, fderiv_id, h1, ContinuousLinearMap.id_apply, id]
  field_simp
  ring

theorem IsEquilibrium.continuousOn_w (hP : P.IsEquilibrium) {X : Space → Space} (hX : P.region.IsPlasmaMap X) :
    ContinuousOn (fun a => P.w a (X a) (fderiv ℝ X a (P.field a)) (fderiv ℝ X a).det) P.region.carrier := by
  refine ContinuousOn.congr (((hP.continuousOn_energyDensity hX).sub
    (hP.continuousOn_energyDensity P.region.isPlasmaMap_id)).add
    (((hP.continuousOn_totalPressure.comp hX.smooth.continuousOn hX.bijOn.mapsTo).mul hX.continuousOn_det).sub
      hP.continuousOn_totalPressure)) fun a ha => ?_
  exact w_map_eq (hX.det_pos a ha)

/-- The derivative of a map of the plasma is periodic. -/
theorem _root_.PlasmaEnergy.Region.IsPlasmaMap.fderiv_add {X : Space → Space} (hG : G.IsRegular)
    (hX : G.IsPlasmaMap X) {a p : Space} (ha : a ∈ G.carrier) (hp : p ∈ G.periods) :
    fderiv ℝ X (a + p) = fderiv ℝ X a := by
  have h1 : ContinuousOn (fun b => fderiv ℝ X (b + p)) G.carrier :=
    hX.smooth.continuousOn_fderiv.comp (by fun_prop) fun b hb => hG.add_mem b hb p hp
  have h2 : EqOn (fun b => fderiv ℝ X (b + p)) (fderiv ℝ X) (interior G.carrier) := by
    intro b hb
    have h3 : (fun x => X (x + p)) =ᶠ[nhds b] fun x => X x + p := by
      filter_upwards [isOpen_interior.mem_nhds hb] with x hx using hX.periodic x (interior_subset hx) p hp
    have h4 := h3.fderiv_eq (𝕜 := ℝ)
    rwa [fderiv_comp_add_right, fderiv_add_const] at h4
  have h5 := h2.of_subset_closure h1 hX.smooth.continuousOn_fderiv interior_subset hG.closure_interior.ge
  exact h5 ha

/-- The integrand of Lemma 1 is periodic. -/
theorem IsEquilibrium.w_map_periodic (hP : P.IsEquilibrium) {X : Space → Space} (hX : P.region.IsPlasmaMap X) :
    ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods,
      P.w (a + p) (X (a + p)) (fderiv ℝ X (a + p) (P.field (a + p))) (fderiv ℝ X (a + p)).det
        = P.w a (X a) (fderiv ℝ X a (P.field a)) (fderiv ℝ X a).det := by
  intro a ha p hp
  obtain ⟨h1, -, h3, h4, h5⟩ := hP.periodic a ha p hp
  have hXa := hX.bijOn.mapsTo ha
  rw [hX.fderiv_add hP.region_regular ha hp, hX.periodic a ha p hp]
  simp only [w, h1, h3, h4, h5, hP.totalPressure_add a ha p hp, hP.totalPressure_add _ hXa p hp,
    (hP.periodic _ hXa p hp).2.2.2.2]

/-- **Lemma 1.** The energy change of a map of the plasma is the integral of the function `w` of equation (4). -/
theorem IsEquilibrium.energy_sub_energy_id (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell)
    {X : Space → Space} (hX : P.region.IsPlasmaMap X) : P.energy X - P.energy id =
      ∫ a in P.region.cell, P.w a (X a) (fderiv ℝ X a (P.field a)) (fderiv ℝ X a).det := by
  have hG := hP.region_regular
  have i1 := hG.integrableOn_cell hb (hP.continuousOn_energyDensity hX)
  have i2 := hG.integrableOn_cell hb (hP.continuousOn_energyDensity P.region.isPlasmaMap_id)
  have i3 := hG.integrableOn_cell hb
    ((hP.continuousOn_totalPressure.comp hX.smooth.continuousOn hX.bijOn.mapsTo).mul hX.continuousOn_det)
  have i4 := hG.integrableOn_cell hb hP.continuousOn_totalPressure
  have h1 := integral_comp_mul_det hG hX hP.totalPressure_add
  have h2 := integral_add (i1.sub i2) (i3.sub i4)
  rw [integral_sub' i1 i2, integral_sub' i3 i4] at h2
  simp only [Pi.mul_apply, Function.comp_apply] at h2
  rw [h1, sub_self, add_zero] at h2
  rw [energy, energy, ← h2]
  exact setIntegral_congr_fun hG.measurableSet_cell fun a ha =>
    (w_map_eq (hX.det_pos a (hG.cell_subset ha))).symm

end Plasma

end PlasmaEnergy
