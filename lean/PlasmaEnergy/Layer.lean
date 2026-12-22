-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Volume

public section

/-!
# Layers between two plates

A layer that is periodic in the two horizontal directions is a regular region, and the integral of a partial
derivative over a cell vanishes when the function has the same values on the two opposite faces.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {L₀ L₁ H : ℝ} {held : Set Space}

theorem mem_layer_carrier {a : Space} : a ∈ (layer L₀ L₁ H held).carrier ↔ 0 ≤ a 2 ∧ a 2 ≤ H := Iff.rfl

theorem mem_layer_cell {a : Space} : a ∈ (layer L₀ L₁ H held).cell ↔
    (0 ≤ a 0 ∧ a 0 < L₀) ∧ (0 ≤ a 1 ∧ a 1 < L₁) ∧ 0 ≤ a 2 ∧ a 2 ≤ H := Iff.rfl

theorem mem_layer_periods {p : Space} : p ∈ (layer L₀ L₁ H held).periods ↔
    ∃ m n : ℤ, p = !₂[m * L₀, n * L₁, 0] := by
  have : (layer L₀ L₁ H held).periods = AddSubgroup.closure {!₂[L₀, 0, 0], !₂[0, L₁, 0]} := rfl
  rw [this, AddSubgroup.mem_closure_pair]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [eq_comm]
  refine Eq.congr_right ?_
  ext i
  fin_cases i <;> simp

private theorem height_isOpenMap : IsOpenMap fun a : Space => a 2 := by
  have h : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) := fun t =>
    ⟨EuclideanSpace.single 2 t, by simp⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).isOpenMap h

private theorem height_continuous : Continuous fun a : Space => a 2 := by fun_prop

private theorem carrier_eq : (layer L₀ L₁ H held).carrier = (fun a : Space => a 2) ⁻¹' Icc 0 H := rfl

theorem frontier_layer (hH : 0 < H) : frontier (layer L₀ L₁ H held).carrier = plates H := by
  rw [carrier_eq, ← height_isOpenMap.preimage_frontier_eq_frontier_preimage height_continuous, frontier_Icc hH.le]
  ext a
  simp [plates]

theorem convex_layer : Convex ℝ (layer L₀ L₁ H held).carrier := by
  exact (convex_Icc (0 : ℝ) H).is_linear_preimage (f := fun a : Space => a 2)
    ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- A layer is a regular region, with any closed periodic set of held points on its plates. -/
theorem layer_isRegular (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (hc : IsClosed held) (hs : held ⊆ plates H)
    (hp : ∀ a ∈ held, ∀ m n : ℤ, a + !₂[m * L₀, n * L₁, 0] ∈ held) : (layer L₀ L₁ H held).IsRegular where
  isClosed := isClosed_Icc.preimage height_continuous
  closure_interior := by
    rw [carrier_eq, ← height_isOpenMap.preimage_interior_eq_interior_preimage height_continuous,
      ← height_isOpenMap.preimage_closure_eq_closure_preimage height_continuous, interior_Icc,
      closure_Ioo hH.ne]
  volume_frontier := convex_layer.addHaar_frontier _
  add_mem := by
    intro a ha p hp'
    obtain ⟨m, n, rfl⟩ := mem_layer_periods.1 hp'
    simpa [mem_layer_carrier] using ha
  countable_periods := by
    refine (countable_range fun q : ℤ × ℤ => (!₂[q.1 * L₀, q.2 * L₁, 0] : Space)).mono ?_
    intro p hp'
    obtain ⟨m, n, rfl⟩ := mem_layer_periods.1 hp'
    exact ⟨(m, n), rfl⟩
  measurableSet_cell := by
    have hm : ∀ i : Fin 3, Measurable fun a : Space => a i := fun i => by fun_prop
    exact ((measurableSet_le measurable_const (hm 0)).inter (measurableSet_lt (hm 0) measurable_const)).inter
      (((measurableSet_le measurable_const (hm 1)).inter (measurableSet_lt (hm 1) measurable_const)).inter
        ((measurableSet_le measurable_const (hm 2)).inter (measurableSet_le (hm 2) measurable_const)))
  cell_subset := fun a ha => ha.2.2
  existsUnique_cell := by
    intro a ha
    obtain ⟨m, hm, hm'⟩ := existsUnique_add_zsmul_mem_Ico h₀ (a 0) 0
    obtain ⟨n, hn, hn'⟩ := existsUnique_add_zsmul_mem_Ico h₁ (a 1) 0
    simp only [zsmul_eq_mul, zero_add, mem_Ico] at hm hn hm' hn'
    refine ⟨!₂[m * L₀, n * L₁, 0], ⟨mem_layer_periods.2 ⟨m, n, rfl⟩, ?_⟩, ?_⟩
    · rw [mem_layer_cell]
      rw [mem_layer_carrier] at ha
      simpa using ⟨hm, hn, ha⟩
    · rintro p ⟨hp', hc'⟩
      obtain ⟨m', n', rfl⟩ := mem_layer_periods.1 hp'
      rw [mem_layer_cell] at hc'
      simp at hc'
      rw [hm' m' hc'.1, hn' n' hc'.2.1]
  isClosed_held := hc
  held_subset := by rw [frontier_layer hH]; exact hs
  held_add_mem := by
    intro a ha p hp'
    obtain ⟨m, n, rfl⟩ := mem_layer_periods.1 hp'
    exact hp a ha m n

theorem isClosed_plates : IsClosed (plates H) :=
  (isClosed_eq height_continuous continuous_const).union (isClosed_eq height_continuous continuous_const)

/-- The layer whose field lines are held by both plates. -/
theorem layer_plates_isRegular (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) :
    (layer L₀ L₁ H (plates H)).IsRegular :=
  layer_isRegular h₀ h₁ hH isClosed_plates subset_rfl fun a ha m n => by simpa [plates] using ha

/-! ## Integrals over a cell -/

/-- The closed box that contains the cell. -/
private def box (L₀ L₁ H : ℝ) : Set Space := WithLp.toLp 2 '' Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H]

private theorem box_subset : box L₀ L₁ H ⊆ (layer L₀ L₁ H held).carrier := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx.1 2, hx.2 2⟩

private theorem isCompact_box : IsCompact (box L₀ L₁ H) :=
  isCompact_Icc.image (PiLp.continuous_toLp 2 _)

private theorem cell_subset_box : (layer L₀ L₁ H held).cell ⊆ box L₀ L₁ H := by
  intro a ha
  rw [mem_layer_cell] at ha
  refine ⟨WithLp.ofLp a, ⟨fun i => ?_, fun i => ?_⟩, rfl⟩
  · fin_cases i
    exacts [ha.1.1, ha.2.1.1, ha.2.2.1]
  · fin_cases i
    exacts [ha.1.2.le, ha.2.1.2.le, ha.2.2.2]

theorem isBounded_layer_cell : Bornology.IsBounded (layer L₀ L₁ H held).cell :=
  isCompact_box.isBounded.subset cell_subset_box

/-- A function that is continuous on the closed layer is integrable over a cell. -/
theorem integrableOn_cell {f : Space → ℝ} (hf : ContinuousOn f (layer L₀ L₁ H held).carrier) :
    IntegrableOn f (layer L₀ L₁ H held).cell :=
  ((hf.mono box_subset).integrableOn_compact isCompact_box).mono_set cell_subset_box

private theorem setIntegral_cell (f : Space → ℝ) : ∫ a in (layer L₀ L₁ H held).cell, f a
    = ∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], f (WithLp.toLp 2 x) := by
  have he : MeasurableEmbedding (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb he]
  refine setIntegral_congr_set ?_
  have h1 : (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) ⁻¹' (layer L₀ L₁ H held).cell
      = univ.pi ![Ico 0 L₀, Ico 0 L₁, Icc 0 H] := by
    ext x
    simp [mem_layer_cell, Fin.forall_fin_succ, mem_pi]
  have h2 : Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H] = univ.pi ![Icc 0 L₀, Icc 0 L₁, Icc 0 H] := by
    ext x
    simp only [← pi_univ_Icc, mem_pi, Fin.forall_fin_succ]
    simp
  rw [h1, h2, volume_pi]
  refine Measure.ae_eq_set_pi fun i _ => ?_
  fin_cases i
  · exact Ico_ae_eq_Icc
  · exact Ico_ae_eq_Icc
  · exact Filter.EventuallyEq.rfl

/-- The integral of a partial derivative over a cell is zero if the function has the same values on the two
opposite faces. -/
theorem integral_partial_eq_zero (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁) (hH : 0 ≤ H) (i : Fin 3) {h : Space → ℝ}
    (hh : ∀ a ∈ (layer L₀ L₁ H held).carrier, ContDiffAt ℝ 1 h a)
    (hface : ∀ a ∈ (layer L₀ L₁ H held).carrier, a i = 0 →
      h (a + EuclideanSpace.single i ((![L₀, L₁, H] : Fin 3 → ℝ) i)) = h a) :
    ∫ a in (layer L₀ L₁ H held).cell, fderiv ℝ h a (EuclideanSpace.single i 1) = 0 := by
  have hle : (0 : Fin 3 → ℝ) ≤ ![L₀, L₁, H] := by
    intro j; fin_cases j
    exacts [h₀, h₁, hH]
  have hmem : ∀ x ∈ Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], (WithLp.toLp 2 x : Space) ∈ (layer L₀ L₁ H held).carrier :=
    fun x hx => box_subset ⟨x, hx, rfl⟩
  let e : (Fin 3 → ℝ) →L[ℝ] Space := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm : _ →L[ℝ] _)
  have he : ∀ x, e x = WithLp.toLp 2 x := fun x => rfl
  let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j x => if j = i then h (WithLp.toLp 2 x) else 0
  let f' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun j x =>
    if j = i then (fderiv ℝ h (WithLp.toLp 2 x)).comp e else 0
  have hsum : ∀ x, ∑ j, f' j x (Pi.single j 1) = fderiv ℝ h (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := by
    intro x
    rw [Finset.sum_eq_single i]
    · simp only [f', if_true]; rfl
    · intro j _ hj; simp [f', hj]
    · simp
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ => fderiv ℝ h (WithLp.toLp 2 x) (EuclideanSpace.single i 1))
      (Icc 0 ![L₀, L₁, H]) := by
    intro x hx
    have h1 : ContinuousAt (fderiv ℝ h) (WithLp.toLp 2 x) :=
      ((hh _ (hmem x hx)).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun x : Fin 3 → ℝ => (WithLp.toLp 2 x : Space)) x :=
      (PiLp.continuous_toLp 2 _).continuousAt
    exact ((h1.comp h2).clm_apply continuousAt_const).continuousWithinAt
  have key := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin 3 → ℝ) ![L₀, L₁, H] hle f f' ∅
    countable_empty ?_ ?_ ?_
  · rw [setIntegral_cell]
    simp only [hsum] at key
    rw [key]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp only [f, if_true]
      rw [sub_eq_zero]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hx0 : j.insertNth (0 : ℝ) x ∈ Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H] := by
        rw [Fin.insertNth_mem_Icc]
        exact ⟨⟨le_rfl, hle j⟩, hx⟩
      have h3 := hface _ (hmem _ hx0) (by simp)
      simp only [Pi.zero_apply]
      rw [← h3]
      congr 1
      ext l
      refine Fin.succAboveCases j ?_ (fun l => ?_) l
      · simp
      · simp [Fin.succAbove_ne]
    · simp [f, hj]
  · intro j
    by_cases hj : j = i
    · simp only [f, hj, if_true]
      intro x hx
      exact ((hh _ (hmem x hx)).continuousAt.comp (PiLp.continuous_toLp 2 _).continuousAt).continuousWithinAt
    · simp only [f, hj, if_false]; exact continuousOn_const
  · rintro x ⟨hx, -⟩ j
    have hx' : x ∈ Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H] :=
      ⟨fun l => (hx l (mem_univ l)).1.le, fun l => (hx l (mem_univ l)).2.le⟩
    by_cases hj : j = i
    · simp only [f, f', hj, if_true]
      have h4 : HasFDerivAt h (fderiv ℝ h (e x)) (e x) :=
        ((hh _ (hmem x hx')).differentiableAt (by simp)).hasFDerivAt
      exact h4.comp x e.hasFDerivAt
    · simp only [f, f', hj, if_false]; exact hasFDerivAt_const _ _
  · simp only [hsum]
    exact hcont.integrableOn_compact isCompact_Icc

end PlasmaEnergy
