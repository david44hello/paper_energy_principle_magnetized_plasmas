-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FieldFlow

public section

/-!
# The integral of a derivative along the field vanishes

Let `A_t` be the set of the points of the cell whose trajectory stays in the region and off the held walls up to the
time `t`. The flow carries `A_t`, up to periods, to `A_{-t}` and preserves the volume, so the integral of
`f(φ_t a) - f(a)` over `A_t` is the difference of the integrals of `f` over `A_{-t}` and `A_t`. A trajectory can leave
the region only through a held wall, where `f = 0`. So `f` is of the order `t` off `A_t`, and almost every point of the
cell lies in `A_t` for small `t`. Division by `t` and the limit `t → 0` give the theorem.
-/

open scoped ContDiff NNReal Topology
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma}

namespace FieldDerivative

/-- What is needed about the flow near the cell. The cell lies in the ball of radius `R`; the field `B'` of the flow
agrees with the field of the plasma near the part of the region in the ball of radius `R + 3`; and for `|t| ≤ δ` the
flow moves the points of the ball of radius `R + 1` by `1` at most. -/
structure IsLocalFlow (P : Plasma) (φ : ℝ → Space → Space) (B' : Space → Space) (O : Set Space) (R δ : ℝ) : Prop where
  isOpen : IsOpen O
  subset : P.region.carrier ∩ Metric.closedBall 0 (R + 3) ⊆ O
  eq : ∀ a ∈ O, B' a = P.field a
  lipschitz : ∃ L, LipschitzWith L B'
  contDiff : ContDiff ℝ 1 (fun q : ℝ × Space => φ q.1 q.2)
  zero : ∀ a, φ 0 a = a
  add : ∀ s t a, φ (s + t) a = φ s (φ t a)
  deriv : ∀ a t, HasDerivAt (fun r => φ r a) (B' (φ t a)) t
  det : ∀ a t, (∀ s ∈ uIcc 0 t, φ s a ∈ O ∧ LinearMap.trace ℝ Space (fderiv ℝ P.field (φ s a)) = 0) →
    (fderiv ℝ (φ t) a).det = 1
  cell : P.region.cell ⊆ Metric.closedBall 0 R
  pos : 0 < δ
  near : ∀ a ∈ Metric.closedBall (0 : Space) (R + 1), ∀ t, |t| ≤ δ → ‖φ t a - a‖ ≤ 1

/-- The points of the cell whose trajectory stays in the region and off the held walls up to the time `t`. -/
def good (P : Plasma) (φ : ℝ → Space → Space) (t : ℝ) : Set Space :=
  {a | a ∈ P.region.cell ∧ ∀ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.carrier ∧ φ (s * t) a ∉ P.region.held}

variable {φ : ℝ → Space → Space} {B' : Space → Space} {O : Set Space} {R δ t : ℝ}

theorem abs_mul_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ δ) : |s * t| ≤ δ := by
  rw [abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans ht

namespace IsLocalFlow

theorem norm_le (h : IsLocalFlow P φ B' O R δ) {a : Space} (ha : a ∈ P.region.cell) (ht : |t| ≤ δ) :
    ‖φ t a‖ ≤ R + 1 := by
  have h1 := mem_closedBall_zero_iff.1 (h.cell ha)
  have h2 := h.near a (Metric.closedBall_subset_closedBall (by linarith) (h.cell ha)) t ht
  calc ‖φ t a‖ = ‖a + (φ t a - a)‖ := by rw [add_sub_cancel]
    _ ≤ ‖a‖ + ‖φ t a - a‖ := norm_add_le _ _
    _ ≤ R + 1 := add_le_add h1 h2

theorem mem_open (h : IsLocalFlow P φ B' O R δ) {b : Space} (hb : b ∈ P.region.carrier) (hR : ‖b‖ ≤ R + 3) : b ∈ O :=
  h.subset ⟨hb, mem_closedBall_zero_iff.2 hR⟩

theorem hasDerivAt_mul (h : IsLocalFlow P φ B' O R δ) (a : Space) (t s : ℝ) :
    HasDerivAt (fun r => φ (r * t) a) (t • B' (φ (s * t) a)) s := by
  have h1 : HasDerivAt (fun r : ℝ => r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
  exact (h.deriv a (s * t)).scomp s h1

/-- The flow commutes with a period as long as the trajectory and its translate stay in the part of the region
where the two fields agree. -/
theorem comm (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) {a p : Space} (hp : p ∈ P.region.periods)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.carrier ∧ ‖φ (s * t) a‖ ≤ R + 3 ∧ ‖φ (s * t) a + p‖ ≤ R + 3) :
    ∀ s ∈ Icc (0 : ℝ) 1, φ (s * t) (a + p) = φ (s * t) a + p := by
  obtain ⟨L, hL⟩ := h.lipschitz
  refine ODE_solution_unique (v := fun _ x => t • B' x) (K := ‖t‖₊ * L) (fun _ => (lipschitzWith_smul t).comp hL)
    (fun s _ => (h.hasDerivAt_mul (a + p) t s).continuousAt.continuousWithinAt)
    (fun s _ => (h.hasDerivAt_mul (a + p) t s).hasDerivWithinAt)
    (fun s _ => ((h.hasDerivAt_mul a t s).add_const p).continuousAt.continuousWithinAt) (fun s hs => ?_)
    (by simp [h.zero])
  obtain ⟨h2, h3, h4⟩ := h1 s (Ico_subset_Icc_self hs)
  have h5 : B' (φ (s * t) a + p) = B' (φ (s * t) a) := by
    rw [h.eq _ (h.mem_open h2 h3), h.eq _ (h.mem_open (hP.region_regular.add_mem _ h2 p hp) h4),
      (hP.periodic _ h2 p hp).1]
  rw [h5]
  exact ((h.hasDerivAt_mul a t s).add_const p).hasDerivWithinAt

/-- The end point of a good trajectory starts a good trajectory backwards, also after a translation into the
cell. -/
theorem back (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) (ht : |t| ≤ δ) {a p : Space}
    (ha : a ∈ good P φ t) (hp : p ∈ P.region.periods) (hc : φ t a + p ∈ P.region.cell) :
    φ t a + p ∈ good P φ (-t) ∧ φ (-t) (φ t a + p) = a + p := by
  have e1 : ∀ s : ℝ, φ (s * -t) (φ t a) = φ ((1 - s) * t) a := fun s => by rw [← h.add]; ring_nf
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := h.comm (t := -t) hP (a := φ t a) hp (fun s hs => by
    rw [e1]
    have h2 := h.norm_le ha.1 (abs_mul_le (e2 s hs) ht)
    refine ⟨(ha.2 _ (e2 s hs)).1, by linarith, ?_⟩
    have h3 := h.near (φ t a) (mem_closedBall_zero_iff.2 (h.norm_le ha.1 ht)) (s * -t)
      (by rw [mul_neg, abs_neg]; exact abs_mul_le hs ht)
    rw [e1] at h3
    calc ‖φ ((1 - s) * t) a + p‖ = ‖(φ t a + p) + (φ ((1 - s) * t) a - φ t a)‖ := by congr 1; abel
      _ ≤ ‖φ t a + p‖ + ‖φ ((1 - s) * t) a - φ t a‖ := norm_add_le _ _
      _ ≤ R + 3 := by have := mem_closedBall_zero_iff.1 (h.cell hc); linarith)
  refine ⟨⟨hc, fun s hs => ?_⟩, ?_⟩
  · rw [h1 s hs, e1]
    obtain ⟨h2, h3⟩ := ha.2 _ (e2 s hs)
    refine ⟨hP.region_regular.add_mem _ h2 p hp, fun h4 => h3 ?_⟩
    have := hP.region_regular.held_add_mem _ h4 _ (neg_mem hp)
    rwa [add_neg_cancel_right] at this
  · have h2 := h1 1 ⟨zero_le_one, le_rfl⟩
    rw [e1] at h2
    simpa [h.zero] using h2

/-- Two good trajectories whose ends differ by a period are equal. -/
theorem eq_of_add (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) (ht : |t| ≤ δ) {a b p : Space}
    (ha : a ∈ good P φ t) (hb : b ∈ good P φ t) (hp : p ∈ P.region.periods) (hab : φ t a + p = φ t b) :
    p = 0 := by
  have hG := hP.region_regular
  have ha' := hG.cell_subset ha.1
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := hG.existsUnique_cell _ (ha.2 1 ⟨zero_le_one, le_rfl⟩).1
  rw [one_mul] at hq'
  have h1 := (h.back hP ht ha hq hq').2
  have h2 := (h.back hP ht hb (p := q - p) (sub_mem hq hp) (by rwa [← hab, add_add_sub_cancel])).2
  rw [← hab, add_add_sub_cancel, h1] at h2
  have h3 : a + p = b := by
    have : b = a + q - (q - p) := by rw [h2, add_sub_cancel_right]
    rw [this]; abel
  exact (hG.existsUnique_cell a ha').unique ⟨hp, h3 ▸ hb.1⟩ ⟨zero_mem _, by simpa using ha.1⟩

/-- A trajectory that starts at a point off the held walls stays in the region for a short time. -/
theorem eventually_mem (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) {b : Space} (hb : b ∈ P.region.carrier)
    (hR : ‖b‖ ≤ R + 3) (hh : b ∉ P.region.held) : ∀ᶠ r in 𝓝 (0 : ℝ), φ r b ∈ P.region.carrier := by
  have hcont : ContinuousAt (fun r => φ r b) 0 := (h.deriv b 0).continuousAt
  by_cases hi : b ∈ interior P.region.carrier
  · have h1 : interior P.region.carrier ∈ 𝓝 (φ 0 b) := by rw [h.zero]; exact isOpen_interior.mem_nhds hi
    filter_upwards [hcont.preimage_mem_nhds h1] with r hr using interior_subset hr
  · obtain ⟨L, hL⟩ := h.lipschitz
    obtain ⟨ε, hε, c, hc0, hc⟩ := hP.tangent b ⟨⟨subset_closure hb, hi⟩, hh⟩
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ O ∧ r ∈ Ioo (-ε) ε :=
      Filter.inter_mem ((hc 0 h0).1.continuousAt.preimage_mem_nhds
        (by rw [hc0]; exact h.isOpen.mem_nhds (h.mem_open hb hR))) (Ioo_mem_nhds h0.1 h0.2)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h2 : EqOn (fun r => φ r b) c (Ioo (-η) η) := by
      refine ODE_solution_unique_of_mem_Ioo (v := fun _ => B') (s := fun _ => univ) (K := L) (t₀ := 0)
        (fun _ _ => hL.lipschitzOnWith) ⟨by linarith, hη⟩ (fun t _ => ⟨h.deriv b t, mem_univ _⟩)
        (fun t ht => ⟨?_, mem_univ _⟩) (by rw [h.zero, hc0])
      obtain ⟨h3, h4⟩ := hball t (by simpa [Real.ball_eq_Ioo] using ht)
      rw [h.eq _ h3]
      exact (hc t h4).1
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with r hr
    have h3 : r ∈ Ioo (-η) η := by simpa [Real.ball_eq_Ioo] using hr
    have h4 : φ r b = c r := h2 h3
    rw [h4]
    exact (hc r (hball r hr).2).2

/-- A trajectory that starts in the cell is good, or it meets a held wall before it leaves the region. -/
theorem good_or_held (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) (ht : |t| ≤ δ) {a : Space}
    (ha : a ∈ P.region.cell) : a ∈ good P φ t ∨ ∃ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.held ∧
      ∀ r ∈ Icc 0 s, φ (r * t) a ∈ P.region.carrier := by
  refine or_iff_not_imp_right.2 fun hh => ?_
  push Not at hh
  have hcont : Continuous fun r => φ r a := continuous_iff_continuousAt.2 fun r => (h.deriv a r).continuousAt
  let Z : Set ℝ := {s | ∀ u ∈ Icc (0 : ℝ) 1, φ (u * s * t) a ∈ P.region.carrier}
  have hZ : IsClosed Z := by
    simp only [Z, ofPred_forall]
    refine isClosed_biInter fun u _ => hP.region_regular.isClosed.preimage (hcont.comp (by fun_prop))
  have key : ∀ s ∈ Z, 0 ≤ s → ∀ r ∈ Icc 0 s, φ (r * t) a ∈ P.region.carrier := by
    intro s hs h0 r hr
    rcases h0.eq_or_lt with h1 | h1
    · have : r = 0 := le_antisymm (h1 ▸ hr.2) hr.1
      rw [this, zero_mul, h.zero]
      exact hP.region_regular.cell_subset ha
    · have := hs (r / s) ⟨div_nonneg hr.1 h0, (div_le_one h1).2 hr.2⟩
      rwa [div_mul_cancel₀ _ h1.ne'] at this
  have key2 : ∀ s ∈ Z, s ∈ Icc (0 : ℝ) 1 → φ (s * t) a ∈ P.region.carrier ∧ φ (s * t) a ∉ P.region.held := by
    intro s hs h0
    refine ⟨key s hs h0.1 s ⟨h0.1, le_rfl⟩, fun h1 => ?_⟩
    obtain ⟨r, hr, hr'⟩ := hh s h0 h1
    exact hr' (key s hs h0.1 r hr)
  have hsub : Icc (0 : ℝ) 1 ⊆ Z := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hZ.inter isClosed_Icc) (fun u _ => ?_) fun x hx => ?_
    · simpa [h.zero] using hP.region_regular.cell_subset ha
    · obtain ⟨hxZ, hx01⟩ := hx
      obtain ⟨h1, h2⟩ := key2 x hxZ (Ico_subset_Icc_self hx01)
      have h3 := h.norm_le ha (abs_mul_le (Ico_subset_Icc_self hx01) ht)
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually_mem hP h1 (by linarith) h2)
      have h4 : ∀ᶠ y in 𝓝 x, |(y - x) * t| < η := by
        have : Continuous fun y : ℝ => |(y - x) * t| := by fun_prop
        exact (this.tendsto x).eventually_lt_const (by simpa using hη)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with y hy hxy u hu
      rw [mem_Ioi] at hxy
      rcases le_or_gt (u * y) x with h5 | h5
      · exact key x hxZ hx01.1 _ ⟨mul_nonneg hu.1 (hx01.1.trans hxy.le), h5⟩
      · have h6 : φ (u * y * t) a = φ ((u * y - x) * t) (φ (x * t) a) := by
          rw [← h.add]; congr 1; ring
        rw [h6]
        refine hball _ ?_
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        refine lt_of_le_of_lt ?_ hy
        rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 h5), abs_of_pos (sub_pos.2 hxy)]
        have h7 : u * y ≤ y := mul_le_of_le_one_left (hx01.1.trans hxy.le) hu.2
        gcongr
  exact ⟨ha, fun s hs => key2 s (hsub hs) hs⟩

/-- Almost every point of the cell is good for all small times. -/
theorem eventually_good (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) {a : Space} (ha : a ∈ P.region.cell)
    (hi : a ∈ interior P.region.carrier) : ∀ᶠ t in 𝓝 (0 : ℝ), a ∈ good P φ t := by
  have hcont : ContinuousAt (fun r => φ r a) 0 := (h.deriv a 0).continuousAt
  have h1 : interior P.region.carrier ∈ 𝓝 (φ 0 a) := by rw [h.zero]; exact isOpen_interior.mem_nhds hi
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.preimage_mem_nhds h1)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with t ht
  refine ⟨ha, fun s hs => ?_⟩
  have h2 : φ (s * t) a ∈ interior P.region.carrier := by
    refine hball _ ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht ⊢
    exact (abs_mul_le hs le_rfl).trans_lt ht
  exact ⟨interior_subset h2, fun h3 => (hP.region_regular.held_subset h3).2 h2⟩

theorem measurableSet_good (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) (t : ℝ) :
    MeasurableSet (good P φ t) := by
  have hG := hP.region_regular
  have hc := h.contDiff.continuous
  have h1 : IsClosed {a | ∀ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.carrier} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun s _ => hG.isClosed.preimage (hc.comp (continuous_const.prodMk continuous_id))
  have h2 : IsClosed {a | ∃ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.held} := by
    have h3 : IsClosed {q : Icc (0 : ℝ) 1 × Space | φ (q.1 * t) q.2 ∈ P.region.held} :=
      hG.isClosed_held.preimage (hc.comp
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd))
    convert isClosedMap_snd_of_compactSpace _ h3 using 1
    ext a
    simp
  have h3 : good P φ t = P.region.cell ∩ ({a | ∀ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.carrier} \
      {a | ∃ s ∈ Icc (0 : ℝ) 1, φ (s * t) a ∈ P.region.held}) := by
    ext a
    simp only [good, mem_ofPred_eq, mem_inter_iff, mem_sdiff, not_exists, not_and]
    exact and_congr_right fun _ => ⟨fun h4 => ⟨fun s hs => (h4 s hs).1, fun s hs => (h4 s hs).2⟩,
      fun h4 s hs => ⟨h4.1 s hs, h4.2 s hs⟩⟩
  rw [h3]
  exact hG.measurableSet_cell.inter (h1.measurableSet.diff h2.measurableSet)

end IsLocalFlow

/-- Two cells of a set that is invariant under a countable group of translations give the same integral of a
periodic function. -/
theorem setIntegral_eq_of_cells {Γ : AddSubgroup Space} (hΓ : (Γ : Set Space).Countable) {S s₁ s₂ : Set Space}
    (hS : MeasurableSet S) (hadd : ∀ a ∈ S, ∀ p ∈ Γ, a + p ∈ S) (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (h₁ : s₁ ⊆ S) (h₂ : s₂ ⊆ S) (hu₁ : ∀ a ∈ S, ∃! p : Space, p ∈ Γ ∧ a + p ∈ s₁)
    (hu₂ : ∀ a ∈ S, ∃! p : Space, p ∈ Γ ∧ a + p ∈ s₂) {f : Space → ℝ}
    (hf : ∀ a ∈ S, ∀ p ∈ Γ, f (a + p) = f a) : ∫ a in s₁, f a = ∫ a in s₂, f a := by
  have hiff : ∀ a, ∀ p ∈ Γ, (a + p ∈ S ↔ a ∈ S) := fun a p hp =>
    ⟨fun h => by simpa using hadd _ h _ (neg_mem hp), fun h => hadd a h p hp⟩
  have hinv : VAddInvariantMeasure Γ Space (volume.restrict S) := by
    refine ⟨fun c s hs => ?_⟩
    have h1 : (fun x : Space => c +ᵥ x) ⁻¹' s ∩ S = (fun x : Space => (c : Space) + x) ⁻¹' (s ∩ S) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, AddSubgroup.vadd_def, vadd_eq_add]
      rw [add_comm, hiff _ _ c.2]
    have h2 : MeasurableSet ((fun x : Space => c +ᵥ x) ⁻¹' s) := by
      simp only [AddSubgroup.vadd_def, vadd_eq_add]
      exact measurable_const_add _ hs
    rw [Measure.restrict_apply h2, h1, measure_preimage_add, Measure.restrict_apply hs]
  have dom : ∀ s : Set Space, MeasurableSet s → s ⊆ S → (∀ a ∈ S, ∃! p : Space, p ∈ Γ ∧ a + p ∈ s) →
      IsAddFundamentalDomain Γ s (volume.restrict S) := by
    intro s hs hsS hu
    refine ⟨hs.nullMeasurableSet, ?_, fun g h hgh => ?_⟩
    · filter_upwards [ae_restrict_mem hS] with a ha
      obtain ⟨p, ⟨hp, hap⟩, -⟩ := hu a ha
      exact ⟨⟨p, hp⟩, by rwa [AddSubgroup.vadd_def, vadd_eq_add, add_comm]⟩
    · refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      simp only [AddSubgroup.vadd_def, vadd_eq_add] at hab
      refine hgh (Subtype.ext (sub_eq_zero.1 ?_))
      refine (hu a (hsS ha)).unique ⟨sub_mem g.2 h.2, ?_⟩ ⟨zero_mem _, by simpa using ha⟩
      have : a + ((g : Space) - h) = b := by
        rw [add_sub_assoc', sub_eq_iff_eq_add, add_comm a, add_comm b, hab]
      rwa [this]
  have : Countable Γ := hΓ.to_subtype
  have h3 := (dom s₁ hs₁ h₁ hu₁).setIntegral_eq (dom s₂ hs₂ h₂ hu₂) (f := S.indicator f) (by
    intro p x
    rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem ((hiff _ _ p.2).2 hx), indicator_of_mem hx, hf x hx p p.2]
    · rw [indicator_of_notMem (fun h => hx ((hiff _ _ p.2).1 h)), indicator_of_notMem hx])
  rw [Measure.restrict_restrict hs₁, Measure.restrict_restrict hs₂, inter_eq_self_of_subset_left h₁,
    inter_eq_self_of_subset_left h₂] at h3
  rw [setIntegral_congr_fun hs₁ fun x hx => (indicator_of_mem (h₁ hx) f).symm, h3]
  exact setIntegral_congr_fun hs₂ fun x hx => indicator_of_mem (h₂ hx) f

theorem exists_mul_of_mem_uIcc {s t : ℝ} (hs : s ∈ uIcc 0 t) : ∃ r ∈ Icc (0 : ℝ) 1, s = r * t := by
  rw [← segment_eq_uIcc, segment_eq_image] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  exact ⟨r, hr, by simp⟩

namespace IsLocalFlow

theorem injective (h : IsLocalFlow P φ B' O R δ) (t : ℝ) : Function.Injective (φ t) := fun a b hab => by
  have h1 : ∀ x, φ (-t) (φ t x) = x := fun x => by rw [← h.add, neg_add_cancel, h.zero]
  rw [← h1 a, hab, h1]

/-- The flow carries the integral over the good points for `t` to the integral over the good points for `-t`. -/
theorem setIntegral_good (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) (ht : |t| ≤ δ) {f : Space → ℝ}
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, f (a + p) = f a) :
    ∫ a in good P φ t, f (φ t a) = ∫ a in good P φ (-t), f a := by
  have hG := hP.region_regular
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm := h.measurableSet_good hP t
  have hm' := h.measurableSet_good hP (-t)
  have hC : ContDiff ℝ 1 (φ t) := h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ a ∈ good P φ t, HasFDerivWithinAt (φ t) (fderiv ℝ (φ t) a) (good P φ t) a := fun a _ =>
    (hC.differentiable one_ne_zero a).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (φ t) (good P φ t) := (h.injective t).injOn
  have hdet : ∀ a ∈ good P φ t, (fderiv ℝ (φ t) a).det = 1 := by
    refine fun a ha => h.det a t fun s hs => ?_
    obtain ⟨r, hr, rfl⟩ := exists_mul_of_mem_uIcc hs
    have h1 := (ha.2 r hr).1
    exact ⟨h.mem_open h1 (by have := h.norm_le ha.1 (abs_mul_le hr ht); linarith), hP.divergence_free _ h1⟩
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hinj f
  rw [setIntegral_congr_fun (g := fun a => f (φ t a)) hm fun a ha => by simp [hdet a ha]] at h1
  rw [← h1]
  have himg : MeasurableSet (φ t '' good P φ t) := hm.image_of_continuousOn_injOn hC.continuous.continuousOn hinj
  let S : Set Space := {b | ∃ p ∈ P.region.periods, b + p ∈ good P φ (-t)}
  have hSD : S ⊆ P.region.carrier := fun b ⟨p, hp, hb⟩ => (hG.add_mem_iff hp).1 (hG.cell_subset hb.1)
  have hSm : MeasurableSet S := by
    have : S = ⋃ p ∈ (P.region.periods : Set Space), (fun b => b + p) ⁻¹' good P φ (-t) := by
      ext b; simp [S]
    rw [this]
    exact MeasurableSet.biUnion hG.countable_periods fun p _ => measurable_add_const p hm'
  have hend : ∀ a ∈ good P φ t, φ t a ∈ P.region.carrier := fun a ha => by simpa using (ha.2 1 one).1
  refine setIntegral_eq_of_cells hG.countable_periods hSm ?_ himg hm' ?_ ?_ ?_ ?_
    (fun a ha p hp => hper a (hSD ha) p hp)
  · rintro b ⟨p, hp, hb⟩ q hq
    exact ⟨p - q, sub_mem hp hq, by rwa [add_add_sub_cancel]⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨q, ⟨hq, hq'⟩, -⟩ := hG.existsUnique_cell _ (hend a ha)
    exact ⟨q, hq, (h.back hP ht ha hq hq').1⟩
  · exact fun b hb => ⟨0, zero_mem _, by simpa using hb⟩
  · rintro b ⟨p, hp, hb⟩
    have ht' : |-t| ≤ δ := by rwa [abs_neg]
    have h2 : φ (-t) (b + p) ∈ P.region.carrier := by simpa using (hb.2 1 one).1
    obtain ⟨q, ⟨hq, hq'⟩, -⟩ := hG.existsUnique_cell _ h2
    obtain ⟨h3, h4⟩ := h.back hP ht' hb hq hq'
    rw [neg_neg] at h3 h4
    refine ⟨p + q, ⟨add_mem hp hq, _, h3, by rw [h4, add_assoc]⟩, ?_⟩
    rintro r ⟨hr, a, ha, har⟩
    have h5 : φ t (φ (-t) (b + p) + q) + (r - (p + q)) = φ t a := by rw [h4, har]; abel
    exact sub_eq_zero.1 (h.eq_of_add hP ht h3 ha (sub_mem hr (add_mem hp hq)) h5)
  · rintro b ⟨p, hp, hb⟩
    refine ⟨p, ⟨hp, hb⟩, fun q hq => ?_⟩
    exact (hG.existsUnique_cell b (hSD ⟨p, hp, hb⟩)).unique ⟨hq.1, hq.2.1⟩ ⟨hp, hb.1⟩

/-- Along a trajectory in the region `f` changes by `C |t|` at most, if `C` bounds its derivative along
the field. -/
theorem abs_sub_le (h : IsLocalFlow P φ B' O R δ) (ht : |t| ≤ δ) {f : Space → ℝ} (hf : SmoothUpTo P.region.carrier f)
    {C : ℝ} (hC : ∀ b ∈ P.region.carrier ∩ Metric.closedBall 0 (R + 3), ‖fderiv ℝ f b (P.field b)‖ ≤ C)
    {a : Space} (ha : a ∈ P.region.cell) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hD : ∀ r ∈ Icc 0 s, φ (r * t) a ∈ P.region.carrier) : |f (φ (s * t) a) - f a| ≤ C * |t| := by
  have hd : ∀ r ∈ Icc 0 s, ‖φ (r * t) a‖ ≤ R + 3 := fun r hr => by
    have := h.norm_le ha (abs_mul_le ⟨hr.1, hr.2.trans hs.2⟩ ht); linarith
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => f (φ (r * t) a))
    (f' := fun r => fderiv ℝ f (φ (r * t) a) (t • P.field (φ (r * t) a))) (s := Icc 0 s) (x := 0) (y := s)
    (C := C * |t|) (fun r hr => ?_) (fun r hr => ?_) (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
  · have hC0 : 0 ≤ C * |t| := by
      have := hC _ ⟨hD 0 ⟨le_rfl, hs.1⟩, mem_closedBall_zero_iff.2 (hd 0 ⟨le_rfl, hs.1⟩)⟩
      exact mul_nonneg ((norm_nonneg _).trans this) (abs_nonneg t)
    simp only [zero_mul, h.zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at h1
    exact h1.trans (mul_le_of_le_one_right hC0 hs.2)
  · have h2 := h.hasDerivAt_mul a t r
    rw [h.eq _ (h.mem_open (hD r hr) (hd r hr))] at h2
    exact ((hf.differentiableAt (hD r hr)).hasFDerivAt.comp_hasDerivAt r h2).hasDerivWithinAt
  · rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _ ⟨hD r hr, mem_closedBall_zero_iff.2 (hd r hr)⟩) (abs_nonneg t)

/-- At a point that is not good `f` is small, because the trajectory meets a held wall, where `f` vanishes. -/
theorem abs_le_of_not_good (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) (ht : |t| ≤ δ) {f : Space → ℝ}
    (hf : SmoothUpTo P.region.carrier f) (h0 : ∀ a ∈ P.region.held, f a = 0) {C : ℝ}
    (hC : ∀ b ∈ P.region.carrier ∩ Metric.closedBall 0 (R + 3), ‖fderiv ℝ f b (P.field b)‖ ≤ C) {a : Space}
    (ha : a ∈ P.region.cell) (hg : a ∉ good P φ t) : |f a| ≤ C * |t| := by
  obtain ⟨s, hs, h1, h2⟩ := (h.good_or_held hP ht ha).resolve_left hg
  have h3 := h.abs_sub_le ht hf hC ha hs h2
  rwa [h0 _ h1, zero_sub, abs_neg] at h3

/-- A function that is continuous on the region is integrable over the good points, also after the flow. -/
theorem integrableOn_comp (h : IsLocalFlow P φ B' O R δ) (hP : P.IsBalanced) {f : Space → ℝ}
    (hf : ContinuousOn f P.region.carrier) (t : ℝ) : IntegrableOn (fun a => f (φ t a)) (good P φ t) := by
  have hc : Continuous (φ t) := h.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact (Metric.closedBall (0 : Space) R ∩ φ t ⁻¹' P.region.carrier) :=
    (isCompact_closedBall _ _).inter_right (hP.region_regular.isClosed.preimage hc)
  refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact hK ?_) fun a ha => ⟨h.cell ha.1, ?_⟩
  · exact hf.comp hc.continuousOn fun a ha => ha.2
  · simpa using (ha.2 1 ⟨zero_le_one, le_rfl⟩).1

end IsLocalFlow

/-- Near a bounded cell there is a flow with the properties that are needed. -/
theorem exists_isLocalFlow (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.cell) :
    ∃ φ B' O R δ, IsLocalFlow P φ B' O R δ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Space)
  have hK : IsCompact (P.region.carrier ∩ Metric.closedBall 0 (R + 3)) :=
    (isCompact_closedBall _ _).inter_left hP.region_regular.isClosed
  obtain ⟨U, hU, hDU, hBU⟩ := hP.smooth_field
  obtain ⟨φ, B', O, hO, hKO, hBO, -, hL, hC, hzero, hadd, hderiv, hdet⟩ :=
    exists_flow hK ⟨U, hU, inter_subset_left.trans hDU, hBU⟩
  have hn : IsOpen {q : ℝ × Space | ‖φ q.1 q.2 - q.2‖ < 1} :=
    isOpen_lt (hC.continuous.sub continuous_snd).norm continuous_const
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_closedBall (0 : Space) (R + 1)) hn (by
      rintro ⟨r, a⟩ ⟨hr, -⟩
      obtain rfl : r = 0 := hr
      simp [hzero])
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨φ, B', O, R, η / 2, hO, hKO, hBO, hL, hC, hzero, hadd, hderiv, hdet, hR, by positivity, fun a ha t ht => ?_⟩
  have h1 : t ∈ u := hball (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)
  exact (huv (mk_mem_prod h1 (hv ha))).le

end FieldDerivative

/-- For a field that is divergence-free and tangent to the walls that are not held, and for a smooth periodic
function that vanishes on the held walls, the integral of the derivative along the field is zero. -/
theorem integral_fderiv_field_eq_zero (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.cell) {f : Space → ℝ}
    (hf : SmoothUpTo P.region.carrier f)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, f (a + p) = f a) (h0 : ∀ a ∈ P.region.held, f a = 0) :
    ∫ a in P.region.cell, fderiv ℝ f a (P.field a) = 0 := by
  obtain ⟨φ, B', O, R, δ, h⟩ := FieldDerivative.exists_isLocalFlow hP hb
  have hG := hP.region_regular
  have hK : IsCompact (P.region.carrier ∩ Metric.closedBall 0 (R + 3)) :=
    (isCompact_closedBall _ _).inter_left hG.isClosed
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv.clm_apply hP.smooth_field.continuousOn).mono inter_subset_left)
  let C : ℝ := max C₀ 0
  have hC : ∀ b ∈ P.region.carrier ∩ Metric.closedBall 0 (R + 3), ‖fderiv ℝ f b (P.field b)‖ ≤ C := fun b hb =>
    (hC₀ b hb).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let A : ℝ → Set Space := FieldDerivative.good P φ
  have hAm : ∀ t, MeasurableSet (A t) := h.measurableSet_good hP
  have hAc : ∀ t, A t ⊆ P.region.cell := fun t a ha => ha.1
  have hfi : ∀ t, IntegrableOn f (A t) := fun t => (hG.integrableOn_cell hb hf.continuousOn).mono_set (hAc t)
  have hfφ : ∀ t, IntegrableOn (fun a => f (φ t a)) (A t) := h.integrableOn_comp hP hf.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict P.region.cell) := ⟨by simpa using hb.measure_lt_top⟩
  let F : ℝ → Space → ℝ := fun t => (A t).indicator fun a => t⁻¹ * (f (φ t a) - f a)
  let H : ℝ → Space → ℝ := fun t a => t⁻¹ * ((A (-t)).indicator f a - (A t).indicator f a)
  have hFi : ∀ t, Integrable (F t) := fun t =>
    (integrable_indicator_iff (hAm t)).2 (((hfφ t).sub (hfi t)).const_mul t⁻¹)
  have hHi : ∀ t, Integrable (H t) := fun t =>
    (((integrable_indicator_iff (hAm (-t))).2 (hfi (-t))).sub ((integrable_indicator_iff (hAm t)).2 (hfi t))).const_mul
      t⁻¹
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ |t| ≤ δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h.pos)] with t ht ht'
    exact ⟨ht, by rw [abs_of_pos ht]; exact le_of_lt ht'⟩
  have hFH : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∫ a in P.region.cell, F t a = ∫ a in P.region.cell, H t a := by
    filter_upwards [small] with t ⟨_, ht⟩
    have e1 : ∀ (s : ℝ) (k : Space → ℝ), ∫ a in P.region.cell, (A s).indicator k a = ∫ a in A s, k a := fun s k => by
      rw [setIntegral_indicator (hAm s), inter_eq_self_of_subset_right (hAc s)]
    have e2 := integral_sub ((integrable_indicator_iff (hAm (-t))).2 (hfi (-t))).integrableOn
      ((integrable_indicator_iff (hAm t)).2 (hfi t)).integrableOn (μ := volume.restrict P.region.cell)
    simp only [F, H]
    rw [e1, integral_const_mul, integral_const_mul, integral_sub (hfφ t) (hfi t), h.setIntegral_good hP ht hper, e2,
      e1, e1]
  have interior_ae : ∀ᵐ a ∂volume.restrict P.region.cell, a ∈ P.region.cell ∧ a ∈ interior P.region.carrier := by
    have h1 : ∀ᵐ a ∂volume.restrict P.region.cell, a ∉ frontier P.region.carrier :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hG.volume_frontier)
    filter_upwards [h1, ae_restrict_mem hG.measurableSet_cell] with a h2 h3
    refine ⟨h3, by_contra fun h4 => h2 ⟨subset_closure (hG.cell_subset h3), h4⟩⟩
  have bound : ∀ {t x : ℝ}, 0 < t → |x| ≤ C * |t| → ‖t⁻¹ * x‖ ≤ C := by
    intro t x ht hx
    rw [abs_of_pos ht] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, mul_comm]
    exact hx
  have limF : Filter.Tendsto (fun t => ∫ a in P.region.cell, F t a) (𝓝[>] 0)
      (𝓝 (∫ a in P.region.cell, fderiv ℝ f a (P.field a))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall fun t => (hFi t).aestronglyMeasurable.restrict) ?_ (integrable_const C) ?_
    · filter_upwards [small] with t ⟨ht0, ht⟩
      refine Filter.Eventually.of_forall fun a => ?_
      by_cases ha : a ∈ A t
      · simp only [F, indicator_of_mem ha]
        have h1 := h.abs_sub_le ht hf hC ha.1 one fun r hr => (ha.2 r hr).1
        rw [one_mul] at h1
        exact bound ht0 h1
      · simpa only [F, indicator_of_notMem ha, norm_zero] using hC0
    · filter_upwards [interior_ae] with a ⟨ha, hi⟩
      have hd : HasDerivAt (fun r => f (φ r a)) (fderiv ℝ f a (P.field a)) 0 := by
        have h1 := h.deriv a 0
        have haD := hG.cell_subset ha
        have h2 : ‖a‖ ≤ R + 3 := by have := mem_closedBall_zero_iff.1 (h.cell ha); linarith
        rw [h.zero, h.eq _ (h.mem_open haD h2)] at h1
        exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hf.differentiableAt haD).hasFDerivAt h1 (h.zero a).symm
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) => ht.ne')
      refine h1.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually_good hP ha hi)] with t ht
      simp only [F, indicator_of_mem (show a ∈ A t from ht), zero_add, h.zero, smul_eq_mul]
  have limH : Filter.Tendsto (fun t => ∫ a in P.region.cell, H t a) (𝓝[>] 0)
      (𝓝 (∫ _ in P.region.cell, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall fun t => (hHi t).aestronglyMeasurable.restrict) ?_ (integrable_const C) ?_
    · filter_upwards [small] with t ⟨ht0, ht⟩
      filter_upwards [ae_restrict_mem hG.measurableSet_cell] with a ha
      refine bound ht0 ?_
      have hn := fun h2 : a ∉ A t => h.abs_le_of_not_good hP ht hf h0 hC ha h2
      have hn' := fun h2 : a ∉ A (-t) => h.abs_le_of_not_good hP (by rwa [abs_neg]) hf h0 hC ha h2
      rw [abs_neg] at hn'
      have h3 : 0 ≤ C * |t| := mul_nonneg hC0 (abs_nonneg t)
      by_cases h1 : a ∈ A t <;> by_cases h2 : a ∈ A (-t)
      · simpa [h1, h2] using h3
      · simpa [h1, h2] using hn' h2
      · simpa [h1, h2] using hn h1
      · simpa [h1, h2] using h3
    · filter_upwards [interior_ae] with a ⟨ha, hi⟩
      have h1 := h.eventually_good hP ha hi
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), a ∈ A (-t) :=
        (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2] with t h3 h4
      simp only [H, indicator_of_mem (show a ∈ A t from h3), indicator_of_mem h4, sub_self, mul_zero]
  rw [tendsto_nhds_unique (limF.congr' hFH) limH, integral_zero]

end PlasmaEnergy
