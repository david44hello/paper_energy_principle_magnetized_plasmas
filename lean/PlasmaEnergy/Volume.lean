-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Defs

public section

/-!
# The change of variables behind Lemma 1

A map of the plasma carries a cell of the region to another cell. So the integral of a periodic function over
a cell does not change when it is pulled back with the Jacobian determinant.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

theorem SmoothUpTo.contDiffAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : Set E} {f : E → F} (h : SmoothUpTo D f) {a : E} (ha : a ∈ D) : ContDiffAt ℝ ∞ f a := by
  obtain ⟨U, hU, hDU, hf⟩ := h
  exact hf.contDiffAt (hU.mem_nhds (hDU ha))

theorem _root_.ContDiff.smoothUpTo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) (D : Set E) : SmoothUpTo D f :=
  ⟨univ, isOpen_univ, subset_univ D, h.contDiffOn⟩

variable {G : Region}

namespace Region.IsRegular

theorem measurableSet_carrier (hG : G.IsRegular) : MeasurableSet G.carrier := hG.isClosed.measurableSet

theorem add_mem_iff (hG : G.IsRegular) {a p : Space} (hp : p ∈ G.periods) :
    a + p ∈ G.carrier ↔ a ∈ G.carrier := by
  refine ⟨fun h => ?_, fun h => hG.add_mem a h p hp⟩
  have := hG.add_mem _ h _ (neg_mem hp)
  rwa [add_neg_cancel_right] at this

/-- The periods preserve the volume of the region. -/
theorem vaddInvariant (hG : G.IsRegular) :
    VAddInvariantMeasure G.periods Space (volume.restrict G.carrier) := by
  refine ⟨fun c s hs => ?_⟩
  have h1 : (fun x : Space => c +ᵥ x) ⁻¹' s ∩ G.carrier = (fun x : Space => (c : Space) + x) ⁻¹' (s ∩ G.carrier) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, AddSubgroup.vadd_def, vadd_eq_add]
    rw [add_comm, hG.add_mem_iff c.2]
  have h2 : MeasurableSet ((fun x : Space => c +ᵥ x) ⁻¹' s) := by
    simp only [AddSubgroup.vadd_def, vadd_eq_add]
    exact measurable_const_add _ hs
  rw [Measure.restrict_apply h2, h1, measure_preimage_add, Measure.restrict_apply hs]

/-- A measurable set that contains exactly one translate of every point of the region is a cell. -/
theorem isAddFundamentalDomain (hG : G.IsRegular) {s : Set Space} (hs : MeasurableSet s) (hsG : s ⊆ G.carrier)
    (hu : ∀ a ∈ G.carrier, ∃! p : Space, p ∈ G.periods ∧ a + p ∈ s) :
    IsAddFundamentalDomain G.periods s (volume.restrict G.carrier) := by
  refine ⟨hs.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hG.measurableSet_carrier] with a ha
    obtain ⟨p, ⟨hp, hap⟩, -⟩ := hu a ha
    exact ⟨⟨p, hp⟩, by rwa [AddSubgroup.vadd_def, vadd_eq_add, add_comm]⟩
  · intro g h hgh
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    simp only [AddSubgroup.vadd_def, vadd_eq_add] at hab
    refine hgh (Subtype.ext ?_)
    obtain ⟨p, -, hp⟩ := hu a (hsG ha)
    have h1 : (0 : Space) = p := hp 0 ⟨zero_mem _, by simpa using ha⟩
    have h2 : (g : Space) - h = p := hp _ ⟨sub_mem g.2 h.2, by
      have : a + ((g : Space) - h) = b := by rw [← sub_eq_zero]; rw [← sub_eq_zero] at hab; rw [← neg_eq_zero]; rw [← hab]; abel
      rwa [this]⟩
    exact sub_eq_zero.1 (h2.trans h1.symm)

end Region.IsRegular

/-- The image of a cell is a cell. -/
theorem Region.IsPlasmaMap.existsUnique_image (hG : G.IsRegular) {X : Space → Space} (hX : G.IsPlasmaMap X) :
    ∀ b ∈ G.carrier, ∃! p : Space, p ∈ G.periods ∧ b + p ∈ X '' G.cell := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := hX.bijOn.surjOn hb
  obtain ⟨p, ⟨hp, hap⟩, hu⟩ := hG.existsUnique_cell a ha
  refine ⟨p, ⟨hp, a + p, hap, hX.periodic a ha p hp⟩, ?_⟩
  rintro r ⟨hr, c, hc, hcr⟩
  refine hu r ⟨hr, ?_⟩
  rw [← hX.periodic a ha r hr] at hcr
  rwa [← hX.bijOn.injOn (hG.cell_subset hc) (hG.add_mem a ha r hr) hcr]

/-- The change of variables of Lemma 1: `∫ f(X) J da = ∫ f da` over a cell, for every periodic `f`. -/
theorem integral_comp_mul_det (hG : G.IsRegular) {X : Space → Space} (hX : G.IsPlasmaMap X) {f : Space → ℝ}
    (hf : ∀ a ∈ G.carrier, ∀ p ∈ G.periods, f (a + p) = f a) :
    ∫ a in G.cell, f (X a) * (fderiv ℝ X a).det = ∫ a in G.cell, f a := by
  have hd : ∀ a ∈ G.cell, HasFDerivWithinAt X (fderiv ℝ X a) G.cell a := fun a ha =>
    ((hX.smooth.contDiffAt (hG.cell_subset ha)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn X G.cell := hX.bijOn.injOn.mono hG.cell_subset
  have hmeas : MeasurableSet (X '' G.cell) :=
    hG.measurableSet_cell.image_of_continuousOn_injOn (fun a ha => (hd a ha).continuousWithinAt) hinj
  have hsub : X '' G.cell ⊆ G.carrier := by
    rintro _ ⟨a, ha, rfl⟩; exact hX.bijOn.mapsTo (hG.cell_subset ha)
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hG.measurableSet_cell hd hinj f
  have h2 : ∫ a in G.cell, f (X a) * (fderiv ℝ X a).det = ∫ x in X '' G.cell, f x := by
    rw [h1]
    refine setIntegral_congr_fun hG.measurableSet_cell fun a ha => ?_
    simp only [abs_of_pos (hX.det_pos a (hG.cell_subset ha)), smul_eq_mul, mul_comm]
  rw [h2]
  have := hG.vaddInvariant
  have : Countable G.periods := hG.countable_periods.to_subtype
  have d1 := hG.isAddFundamentalDomain hmeas hsub (hX.existsUnique_image hG)
  have d2 := hG.isAddFundamentalDomain hG.measurableSet_cell hG.cell_subset hG.existsUnique_cell
  have h3 := d1.setIntegral_eq d2 (f := G.carrier.indicator f) (by
    intro p x
    rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
    by_cases hx : x ∈ G.carrier
    · rw [indicator_of_mem ((hG.add_mem_iff p.2).2 hx), indicator_of_mem hx, hf x hx p p.2]
    · rw [indicator_of_notMem (fun h => hx ((hG.add_mem_iff p.2).1 h)), indicator_of_notMem hx])
  rw [Measure.restrict_restrict hmeas, Measure.restrict_restrict hG.measurableSet_cell,
    inter_eq_self_of_subset_left hsub, inter_eq_self_of_subset_left hG.cell_subset] at h3
  rw [setIntegral_congr_fun hmeas fun x hx => (indicator_of_mem (hsub hx) f).symm, h3]
  exact setIntegral_congr_fun hG.measurableSet_cell fun x hx => indicator_of_mem (hG.cell_subset hx) f

end PlasmaEnergy
