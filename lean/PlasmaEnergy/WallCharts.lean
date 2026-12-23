-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Defs

public section

/-!
# Charts of the smooth part of a wall
-/

open scoped ContDiff Topology
open MeasureTheory Set

namespace PlasmaEnergy

namespace WallCharts

/-! ## Points near a smooth point of the wall -/

/-- A point where the wall is smooth belongs to the wall. -/
theorem mem_frontier {D : Set Space} {p : Space} {g : Space → ℝ} (h : IsWallFunction D p g) : p ∈ frontier D := by
  obtain ⟨-, h0, hne, hD⟩ := h
  refine ⟨subset_closure (hD.self_of_nhds.2 h0.le), fun hi => hne ?_⟩
  refine IsLocalMax.fderiv_eq_zero ?_
  filter_upwards [hD, mem_interior_iff_mem_nhds.1 hi] with x hx hxD
  rw [h0]
  exact hx.1 hxD

/-- The function `g` vanishes at every point of the wall near which `D` is the set `g ≤ 0`. -/
theorem eq_zero_of_mem_frontier {D : Set Space} (hD : IsClosed D) {x : Space} {g : Space → ℝ}
    (hc : ContinuousAt g x) (h : ∀ᶠ z in 𝓝 x, z ∈ D ↔ g z ≤ 0) (hx : x ∈ frontier D) : g x = 0 := by
  have hxD : x ∈ D := hD.frontier_subset hx
  refine le_antisymm (h.self_of_nhds.1 hxD) (not_lt.1 fun hlt => hx.2 ?_)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h, hc.eventually_lt_const hlt] with z hz hz0
  exact hz.2 hz0.le

/-- Near a point where the wall is smooth, the same function describes the wall at every point of the wall. -/
theorem eventually_isWallFunction {D : Set Space} {p : Space} {g : Space → ℝ} (h : IsWallFunction D p g) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 1 g x ∧ fderiv ℝ g x ≠ 0 ∧ ∀ᶠ z in 𝓝 x, z ∈ D ↔ g z ≤ 0 := by
  obtain ⟨hg, -, hne, hD⟩ := h
  have hcont : ContinuousAt (fderiv ℝ g) p := hg.continuousAt_fderiv one_ne_zero
  filter_upwards [hg.eventually (by simp), hcont.eventually_ne hne, hD.eventually_nhds] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## Coordinates in which a given linear form is the first coordinate -/

/-- A linear form that is not zero is the first coordinate of a linear system of coordinates of the space. -/
theorem exists_coordinates (L : Space →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ ℓ : Space ≃L[ℝ] ℝ × (ℝ × ℝ), ∀ v, (ℓ v).1 = L v := by
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (ContinuousLinearMap.ext hcon)
  let R : ℝ →L[ℝ] Space := ContinuousLinearMap.toSpanSingleton ℝ ((L w)⁻¹ • w)
  have hR : Function.RightInverse R L := fun r => by simp [R, hw]
  have hrank : Module.finrank ℝ L.ker = Module.finrank ℝ (ℝ × ℝ) := by
    have h1 : Module.finrank ℝ (LinearMap.ker (L : Space →ₗ[ℝ] ℝ)) + 1 = Module.finrank ℝ Space :=
      Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 => hL (ContinuousLinearMap.coe_injective h0)
    have h2 : Module.finrank ℝ Space = 3 := by simp
    have h3 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [h3]
    change Module.finrank ℝ (LinearMap.ker (L : Space →ₗ[ℝ] ℝ)) = 2
    omega
  let m : L.ker ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq hrank
  exact ⟨(ContinuousLinearEquiv.equivOfRightInverse L R hR).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr m), fun v => rfl⟩

/-- The function `g` is the first coordinate of a system of coordinates of class `C¹` near a point where its derivative is
not zero. -/
theorem exists_straightening {p : Space} {g : Space → ℝ} (hg : ContDiffAt ℝ 1 g p) (hne : fderiv ℝ g p ≠ 0) :
    ∃ e : OpenPartialHomeomorph Space (ℝ × (ℝ × ℝ)), p ∈ e.source ∧ (∀ x, (e x).1 = g x) ∧
      ContDiffAt ℝ 1 e.symm (e p) := by
  obtain ⟨ℓ, hℓ⟩ := exists_coordinates (fderiv ℝ g p) hne
  let q : Space →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ℓ : Space →L[ℝ] ℝ × (ℝ × ℝ))
  let G : Space → ℝ × (ℝ × ℝ) := fun x => (g x, q x)
  have hG : ContDiffAt ℝ 1 G p := hg.prodMk q.contDiff.contDiffAt
  have hG' : HasFDerivAt G (ℓ : Space →L[ℝ] ℝ × (ℝ × ℝ)) p := by
    have h1 : HasFDerivAt G ((fderiv ℝ g p).prod q) p :=
      (hg.differentiableAt one_ne_zero).hasFDerivAt.prodMk q.hasFDerivAt
    have h2 : (fderiv ℝ g p).prod q = (ℓ : Space →L[ℝ] ℝ × (ℝ × ℝ)) := by
      ext v : 1
      exact Prod.ext (hℓ v).symm rfl
    rwa [h2] at h1
  exact ⟨hG.toOpenPartialHomeomorph G hG' one_ne_zero, hG.mem_toOpenPartialHomeomorph_source hG' one_ne_zero,
    fun x => rfl, hG.to_localInverse hG' one_ne_zero⟩

/-! ## The set where a point of the atlas is not covered by earlier charts -/

/-- The part of the domain of a chart whose image avoids an open set is measurable. -/
theorem measurableSet_avoid {V : Set (ℝ × ℝ)} (hV : IsOpen V) {χ : ℝ × ℝ → Space} (hχ : ContinuousOn χ V)
    {O : Set Space} (hO : IsOpen O) : MeasurableSet {y | y ∈ V ∧ χ y ∉ O} := by
  have h1 : {y | y ∈ V ∧ χ y ∉ O} = V \ (V ∩ χ ⁻¹' O) := by
    ext y
    simp only [mem_ofPred_eq, mem_sdiff, mem_inter_iff, mem_preimage, not_and]
    tauto
  rw [h1]
  exact hV.measurableSet.diff (hχ.isOpen_inter_preimage hV hO).measurableSet

/-- Countably many of the open neighbourhoods `O p` of the points `p` of a nonempty set cover the set. -/
theorem exists_sequence_cover {S : Set Space} (hS : S.Nonempty) (O : S → Set Space) (hO : ∀ p, IsOpen (O p))
    (hp : ∀ p : S, (p : Space) ∈ O p) : ∃ f : ℕ → S, S ⊆ ⋃ k, O (f k) := by
  obtain ⟨T, hT, hTO⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hcov : S ⊆ ⋃ i ∈ T, O i := fun x hx => by
    rw [hTO]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨i, hi⟩
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hTne
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨i, ⟨k, rfl⟩, hi⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion.2 ⟨k, hi⟩

end WallCharts

open WallCharts

/-- Near a point where the wall of a closed region is smooth, the wall is the image of an open set of the plane under a
one-to-one map of class `C¹`, whose derivative is tangent to the wall. -/
theorem exists_wall_chart {D : Set Space} (hD : IsClosed D) {p : Space} {g : Space → ℝ} (h : IsWallFunction D p g) :
    ∃ (V : Set (ℝ × ℝ)) (χ : ℝ × ℝ → Space) (O : Set Space), IsOpen V ∧ IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ 1 χ V ∧
      InjOn χ V ∧ χ '' V = frontier D ∩ O ∧
      ∀ y ∈ V, IsWallFunction D (χ y) g ∧ ∀ v, fderiv ℝ g (χ y) (fderiv ℝ χ y v) = 0 := by
  have hp := h
  obtain ⟨hg, h0, hne, -⟩ := h
  obtain ⟨e, hpe, he, hsymm⟩ := exists_straightening hg hne
  have hsymm' : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 1 e.symm (e x) :=
    (e.continuousAt hpe).eventually (hsymm.eventually (by simp))
  obtain ⟨O, hOsub, hO, hpO⟩ := eventually_nhds_iff.1
    ((e.open_source.eventually_mem hpe).and (hsymm'.and (eventually_isWallFunction hp)))
  have hwall : ∀ x ∈ O, g x = 0 → IsWallFunction D x g := fun x hx hx0 =>
    ⟨(hOsub x hx).2.2.1, hx0, (hOsub x hx).2.2.2.1, (hOsub x hx).2.2.2.2⟩
  let ι : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun y => (0, y)
  have hι : ContDiff ℝ 1 ι := contDiff_const.prodMk contDiff_id
  let V : Set (ℝ × ℝ) := ι ⁻¹' (e.target ∩ e.symm ⁻¹' O)
  let χ : ℝ × ℝ → Space := fun y => e.symm (ι y)
  have hV : IsOpen V := (e.isOpen_inter_preimage_symm hO).preimage hι.continuous
  have heχ : ∀ y ∈ V, e (χ y) = ι y := fun y hy => e.right_inv hy.1
  have hχO : ∀ y ∈ V, χ y ∈ O := fun y hy => hy.2
  have hgχ : ∀ y ∈ V, g (χ y) = 0 := fun y hy => by rw [← he, heχ y hy]
  have hχ : ∀ y ∈ V, ContDiffAt ℝ 1 χ y := fun y hy => by
    have h1 := (hOsub _ (hχO y hy)).2.1
    rw [heχ y hy] at h1
    exact h1.comp y hι.contDiffAt
  refine ⟨V, χ, O, hV, hO, hpO, fun y hy => (hχ y hy).contDiffWithinAt, fun y hy z hz hyz => ?_, ?_, fun y hy =>
    ⟨hwall _ (hχO y hy) (hgχ y hy), fun v => ?_⟩⟩
  · have h1 : ι y = ι z := by rw [← heχ y hy, ← heχ z hz, hyz]
    exact (Prod.mk.inj h1).2
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_frontier (hwall _ (hχO y hy) (hgχ y hy)), hχO y hy⟩
    · rintro ⟨hxD, hxO⟩
      obtain ⟨hxe, -, hgx, -, hDx⟩ := hOsub x hxO
      have hx0 : g x = 0 := eq_zero_of_mem_frontier hD hgx.continuousAt hDx hxD
      have h1 : ι (e x).2 = e x := Prod.ext (by rw [he, hx0]) rfl
      have h2 : χ (e x).2 = x := by
        change e.symm (ι (e x).2) = x
        rw [h1, e.left_inv hxe]
      refine ⟨(e x).2, ⟨?_, ?_⟩, h2⟩
      · rw [h1]
        exact e.map_source hxe
      · change χ (e x).2 ∈ O
        rwa [h2]
  · have h1 : HasFDerivAt (fun z => g (χ z)) ((fderiv ℝ g (χ y)).comp (fderiv ℝ χ y)) y :=
      ((hOsub _ (hχO y hy)).2.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp y
        ((hχ y hy).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : (fun z => g (χ z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact hgχ z hz
    have h3 := h1.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h2)
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) h3

/-- The smooth part of the wall of a closed region is the disjoint union of countably many images of measurable sets of
the plane under one-to-one maps of class `C¹`, whose derivatives are tangent to the wall. -/
theorem exists_wall_atlas {D : Set Space} (hD : IsClosed D) :
    ∃ (V A : ℕ → Set (ℝ × ℝ)) (χ : ℕ → ℝ × ℝ → Space),
      (∀ k, IsOpen (V k) ∧ ContDiffOn ℝ 1 (χ k) (V k) ∧ MeasurableSet (A k) ∧ A k ⊆ V k ∧ InjOn (χ k) (A k)) ∧
      (∀ j k, j ≠ k → Disjoint (χ j '' A j) (χ k '' A k)) ∧
      (⋃ k, χ k '' A k) = {p | p ∈ frontier D ∧ ∃ g, IsWallFunction D p g} ∧
      ∀ k, ∀ y ∈ A k, ∃ g, IsWallFunction D (χ k y) g ∧ ∀ v, fderiv ℝ g (χ k y) (fderiv ℝ (χ k) y v) = 0 := by
  let S : Set Space := {p | p ∈ frontier D ∧ ∃ g, IsWallFunction D p g}
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ _ => 0, fun k => ⟨isOpen_empty, contDiffOn_const, MeasurableSet.empty,
      Subset.rfl, injOn_empty _⟩, fun j k _ => by simp, ?_, fun k y hy => hy.elim⟩
    simp only [image_empty, iUnion_empty]
    exact hS.symm
  have hchart : ∀ p : S, ∃ (V : Set (ℝ × ℝ)) (χ : ℝ × ℝ → Space) (O : Set Space) (g : Space → ℝ), IsOpen V ∧
      IsOpen O ∧ (p : Space) ∈ O ∧ ContDiffOn ℝ 1 χ V ∧ InjOn χ V ∧ χ '' V = frontier D ∩ O ∧
      ∀ y ∈ V, IsWallFunction D (χ y) g ∧ ∀ v, fderiv ℝ g (χ y) (fderiv ℝ χ y v) = 0 := by
    rintro ⟨p, hp, g, hg⟩
    obtain ⟨V, χ, O, hdata⟩ := exists_wall_chart hD hg
    exact ⟨V, χ, O, g, hdata⟩
  choose V χ O g hV hO hpO hχ hinj himage hwall using hchart
  obtain ⟨f, hf⟩ := exists_sequence_cover hS O hO hpO
  let A : ℕ → Set (ℝ × ℝ) := fun k => {y | y ∈ V (f k) ∧ χ (f k) y ∉ ⋃ j ∈ Iio k, O (f j)}
  have hAO : ∀ k, ∀ y ∈ A k, χ (f k) y ∈ frontier D ∩ O (f k) := fun k y hy => by
    rw [← himage]
    exact mem_image_of_mem _ hy.1
  have hlt : ∀ j k, j < k → Disjoint (χ (f j) '' A j) (χ (f k) '' A k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    refine hz.2 (mem_iUnion₂.2 ⟨j, hjk, ?_⟩)
    rw [hzy]
    exact (hAO j y hy).2
  refine ⟨fun k => V (f k), A, fun k => χ (f k), fun k => ⟨hV _, hχ _, ?_, fun y hy => hy.1,
    (hinj _).mono fun y hy => hy.1⟩, fun j k hjk => ?_, ?_, fun k y hy => ⟨g (f k), hwall _ y hy.1⟩⟩
  · exact measurableSet_avoid (hV _) (hχ _).continuousOn (isOpen_biUnion fun j _ => hO _)
  · rcases lt_or_gt_of_ne hjk with hjk | hjk
    · exact hlt j k hjk
    · exact (hlt k j hjk).symm
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, y, hy, rfl⟩
      exact ⟨(hAO k y hy).1, g (f k), (hwall _ y hy.1).1⟩
    · intro hx
      have hex : ∃ k, x ∈ O (f k) := mem_iUnion.1 (hf hx)
      classical
      have hmem : x ∈ χ (f (Nat.find hex)) '' V (f (Nat.find hex)) := by
        rw [himage]
        exact ⟨hx.1, Nat.find_spec hex⟩
      obtain ⟨y, hy, hyx⟩ := hmem
      refine ⟨Nat.find hex, y, ⟨hy, fun hcon => ?_⟩, hyx⟩
      obtain ⟨j, hj, hjO⟩ := mem_iUnion₂.1 hcon
      rw [hyx] at hjO
      exact Nat.find_min hex hj hjO

end PlasmaEnergy
