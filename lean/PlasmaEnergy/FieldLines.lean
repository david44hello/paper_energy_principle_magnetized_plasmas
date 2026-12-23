-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FieldFlow

public section

/-!
# The integral over the region as a sum over field lines

If a line needs the time `T`, then `∫ f da` over the region is the integral of `(1/T) ∫_0^T f(c(t)) dt`, because the
flow of the field preserves the volume.

The motion along the lines, `move t a`, is defined on the set `reach` of all `(t, a)` for which the trajectory from `a`
stays in the region and does not meet a held wall. It commutes with the periods and preserves the volume.
* On a line between held walls the motion from a point is defined for an interval of times of length `T`, and the
  formula follows from Tonelli's theorem.
* On a closed line it is defined for all times. The mean value over the time `n` has the same integral as the function
  itself, and it converges to the mean value over the line as `n → ∞`.
-/

open scoped ContDiff ENNReal
open MeasureTheory Set

namespace PlasmaEnergy

/-- The field is smooth up to the walls, periodic and divergence-free on a regular region. -/
structure Region.IsFlux (G : Region) (B : Space → Space) : Prop where
  regular : G.IsRegular
  smooth : SmoothUpTo G.carrier B
  periodic : ∀ a ∈ G.carrier, ∀ p ∈ G.periods, B (a + p) = B a
  divergence_free : ∀ a ∈ G.carrier, LinearMap.trace ℝ Space (fderiv ℝ B a) = 0

theorem Plasma.IsBalanced.isFlux {P : Plasma} (hP : P.IsBalanced) : P.region.IsFlux P.field :=
  ⟨hP.region_regular, hP.smooth_field, fun a ha p hp => (hP.periodic a ha p hp).1, hP.divergence_free⟩

namespace FieldLines

variable {P : Plasma}

/-! ### Trajectories in the closed region -/

/-- On the interval between `0` and `t` the curve `c` is a trajectory of the field inside the closed region. -/
@[expose] def IsTraj (P : Plasma) (c : ℝ → Space) (t : ℝ) : Prop :=
  ∀ s ∈ uIcc 0 t, HasDerivWithinAt c (P.field (c s)) (uIcc 0 t) s ∧ c s ∈ P.region.carrier

theorem IsTraj.continuousOn {c : ℝ → Space} {t : ℝ} (h : IsTraj P c t) : ContinuousOn c (uIcc 0 t) :=
  fun s hs => (h s hs).1.continuousWithinAt

theorem IsTraj.mono {c : ℝ → Space} {t r : ℝ} (h : IsTraj P c t) (hr : r ∈ uIcc 0 t) : IsTraj P c r := fun s hs =>
  have hsub : uIcc 0 r ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc hr
  ⟨(h s (hsub hs)).1.mono hsub, (h s (hsub hs)).2⟩

/-- `φ` is a volume-preserving flow of class `C¹` whose trajectories follow the field as long as they are in `K`. -/
structure IsFlowOn (P : Plasma) (K : Set Space) (φ : ℝ → Space → Space) : Prop where
  contDiff : ContDiff ℝ 1 fun q : ℝ × Space => φ q.1 q.2
  zero : ∀ a, φ 0 a = a
  add : ∀ s t a, φ (s + t) a = φ s (φ t a)
  hasDerivAt : ∀ a t, φ t a ∈ K → HasDerivAt (fun r => φ r a) (P.field (φ t a)) t
  eq : ∀ c t, IsTraj P c t → (∀ s ∈ uIcc 0 t, c s ∈ K) → ∀ s ∈ uIcc 0 t, c s = φ s (c 0)
  det : ∀ a t, (∀ s ∈ uIcc 0 t, φ s a ∈ K) → (fderiv ℝ (φ t) a).det = 1

/-- A trajectory of a globally Lipschitz field is determined by its starting point. -/
theorem eq_of_lipschitz {B' : Space → Space} {L : NNReal} (hL : LipschitzWith L B') {c d : ℝ → Space} {t : ℝ}
    (hc : ∀ s ∈ uIcc 0 t, HasDerivWithinAt c (B' (c s)) (uIcc 0 t) s)
    (hd : ∀ s ∈ uIcc 0 t, HasDerivWithinAt d (B' (d s)) (uIcc 0 t) s) (h0 : c 0 = d 0) :
    ∀ s ∈ uIcc 0 t, c s = d s := by
  have cc : ContinuousOn c (uIcc 0 t) := fun s hs => (hc s hs).continuousWithinAt
  have cd : ContinuousOn d (uIcc 0 t) := fun s hs => (hd s hs).continuousWithinAt
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at *
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => B') (s := fun _ => univ) (K := L)
      (fun _ _ => hL.lipschitzOnWith) cc
      (fun s hs => (hc s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) cd
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) h0
  · rw [uIcc_of_ge ht] at *
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => B') (s := fun _ => univ) (K := L)
      (fun _ _ => hL.lipschitzOnWith) cc
      (fun s hs => (hc s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ => mem_univ _) cd
      (fun s hs => (hd s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ => mem_univ _) h0

theorem smoothUpTo_mono {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D K : Set E} {f : E → F} (h : SmoothUpTo D f) (hK : K ⊆ D) : SmoothUpTo K f := by
  obtain ⟨U, hU, hDU, hf⟩ := h
  exact ⟨U, hU, hK.trans hDU, hf⟩

theorem exists_isFlowOn (hF : P.region.IsFlux P.field) {K : Set Space} (hK : IsCompact K)
    (hKD : K ⊆ P.region.carrier) : ∃ φ, IsFlowOn P K φ := by
  obtain ⟨φ, B', O, -, hKO, hBB, -, ⟨L, hL⟩, h1, h2, h3, h4, h5⟩ := exists_flow hK (smoothUpTo_mono hF.smooth hKD)
  refine ⟨φ, h1, h2, h3, fun a t h => ?_, fun c t hc hcK => ?_, fun a t h => ?_⟩
  · rw [← hBB _ (hKO h)]; exact h4 a t
  · refine eq_of_lipschitz hL (fun s hs => ?_) (fun s _ => (h4 (c 0) s).hasDerivWithinAt) (h2 _).symm
    rw [hBB _ (hKO (hcK s hs))]; exact (hc s hs).1
  · exact h5 a t fun s hs => ⟨hKO (h s hs), hF.divergence_free _ (hKD (h s hs))⟩

/-- Two trajectories in the closed region with the same starting point agree. -/
theorem IsTraj.unique (hF : P.region.IsFlux P.field) {c d : ℝ → Space} {t : ℝ} (hc : IsTraj P c t)
    (hd : IsTraj P d t) (h0 : c 0 = d 0) : ∀ s ∈ uIcc 0 t, c s = d s := by
  have hK : IsCompact (c '' uIcc 0 t ∪ d '' uIcc 0 t) :=
    (isCompact_uIcc.image_of_continuousOn hc.continuousOn).union (isCompact_uIcc.image_of_continuousOn hd.continuousOn)
  obtain ⟨φ, hφ⟩ := exists_isFlowOn hF hK (by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [(hc s hs).2, (hd s hs).2])
  intro s hs
  rw [hφ.eq c t hc (fun s hs => Or.inl ⟨s, hs, rfl⟩) s hs, hφ.eq d t hd (fun s hs => Or.inr ⟨s, hs, rfl⟩) s hs, h0]

/-- A periodic function that is continuous on the closed region is bounded there if the cell is bounded. -/
theorem exists_bound {G : Region} (hG : G.IsRegular) (hb : Bornology.IsBounded G.cell) {F : Type*}
    [NormedAddCommGroup F] {h : Space → F} (hh : ContinuousOn h G.carrier)
    (hper : ∀ a ∈ G.carrier, ∀ p ∈ G.periods, h (a + p) = h a) : ∃ M, 0 ≤ M ∧ ∀ a ∈ G.carrier, ‖h a‖ ≤ M := by
  have h1 : closure G.cell ⊆ G.carrier := closure_minimal hG.cell_subset hG.isClosed
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hh.mono h1)
  refine ⟨max M 0, le_max_right _ _, fun a ha => ?_⟩
  obtain ⟨p, ⟨hp, hap⟩, -⟩ := hG.existsUnique_cell a ha
  rw [← hper a ha p hp]
  exact (hM _ (subset_closure hap)).trans (le_max_left _ _)

theorem IsTraj.norm_le {V : ℝ} (hV : ∀ a ∈ P.region.carrier, ‖P.field a‖ ≤ V) {c : ℝ → Space} {t : ℝ}
    (hc : IsTraj P c t) : ∀ s ∈ uIcc 0 t, ‖c s‖ ≤ ‖c 0‖ + V * |t| := by
  intro s hs
  have h1 := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => (hc r hr).1)
    (fun r hr => hV _ (hc r hr).2) left_mem_uIcc hs
  have h2 : ‖s - 0‖ ≤ |t| := by
    have := abs_sub_left_of_mem_uIcc hs
    simpa using this
  have h3 : 0 ≤ V := (norm_nonneg _).trans (hV _ (hc 0 left_mem_uIcc).2)
  have h4 : c s = c 0 + (c s - c 0) := by abel
  rw [h4]
  exact (norm_add_le _ _).trans (by gcongr; exact h1.trans (by gcongr))

/-! ### The motion along the lines -/

/-- The pairs `(t, a)` such that the trajectory from `a` stays for the time `t` in the region and does not meet a
held wall. -/
@[expose] def reach (P : Plasma) : Set (ℝ × Space) :=
  {q | ∃ c, c 0 = q.2 ∧ IsTraj P c q.1 ∧ ∀ s ∈ uIcc 0 q.1, c s ∉ P.region.held}

open Classical in
/-- The point reached from `a` after the time `t`. -/
@[expose] noncomputable def move (P : Plasma) (t : ℝ) (a : Space) : Space :=
  if h : (t, a) ∈ reach P then h.choose t else a

theorem mem_reach {c : ℝ → Space} {t : ℝ} (hc : IsTraj P c t) (hh : ∀ s ∈ uIcc 0 t, c s ∉ P.region.held) :
    (t, c 0) ∈ reach P := ⟨c, rfl, hc, hh⟩

theorem move_eq (hF : P.region.IsFlux P.field) {c : ℝ → Space} {t : ℝ} (hc : IsTraj P c t)
    (hh : ∀ s ∈ uIcc 0 t, c s ∉ P.region.held) : move P t (c 0) = c t := by
  have h := mem_reach hc hh
  rw [move, dite_eq_left h]
  exact IsTraj.unique hF h.choose_spec.2.1 hc h.choose_spec.1 t right_mem_uIcc

/-- A flow that describes all trajectories that start in the ball of radius `N` and run for a time of at most `N`. -/
theorem exists_flow_nat (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (N : ℝ) :
    ∃ φ K, IsFlowOn P K φ ∧ IsCompact K ∧ K ⊆ P.region.carrier ∧ ∀ a t, ‖a‖ ≤ N → |t| ≤ N →
      ((t, a) ∈ reach P ↔ ∀ s ∈ uIcc 0 t, φ s a ∈ K \ P.region.held) ∧
        ((t, a) ∈ reach P → move P t a = φ t a) := by
  obtain ⟨V, hV0, hV⟩ := exists_bound hF.regular hb hF.smooth.continuousOn hF.periodic
  have hK : IsCompact (P.region.carrier ∩ Metric.closedBall 0 (N + V * N)) :=
    (isCompact_closedBall _ _).inter_left hF.regular.isClosed
  obtain ⟨φ, hφ⟩ := exists_isFlowOn hF hK inter_subset_left
  refine ⟨φ, _, hφ, hK, inter_subset_left, fun a t ha ht => ?_⟩
  have key : ∀ c, c 0 = a → IsTraj P c t → (∀ s ∈ uIcc 0 t, c s ∈ P.region.carrier ∩ Metric.closedBall 0 (N + V * N)) ∧
      ∀ s ∈ uIcc 0 t, c s = φ s a := by
    rintro c rfl hc
    have h1 : ∀ s ∈ uIcc 0 t, c s ∈ P.region.carrier ∩ Metric.closedBall 0 (N + V * N) := fun s hs =>
      ⟨(hc s hs).2, by
        rw [mem_closedBall_zero_iff]
        exact (hc.norm_le hV s hs).trans (by gcongr)⟩
    exact ⟨h1, hφ.eq c t hc h1⟩
  refine ⟨⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨c, h0, hc, hh⟩ s hs
    obtain ⟨h1, h2⟩ := key c h0 hc
    rw [← h2 s hs]
    exact ⟨h1 s hs, hh s hs⟩
  · exact ⟨fun s => φ s a, hφ.zero a, fun s hs => ⟨(hφ.hasDerivAt a s (h s hs).1).hasDerivWithinAt, (h s hs).1.1⟩,
      fun s hs => (h s hs).2⟩
  · rintro ⟨c, h0, hc, hh⟩
    obtain ⟨-, h2⟩ := key c h0 hc
    rw [← h2 t right_mem_uIcc, ← move_eq hF hc hh, h0]

theorem mem_of_mem_reach {t : ℝ} {a : Space} (h : (t, a) ∈ reach P) :
    a ∈ P.region.carrier ∧ a ∉ P.region.held := by
  obtain ⟨c, h0, hc, hh⟩ := h
  simp only at h0 hc hh
  rw [← h0]
  exact ⟨(hc 0 left_mem_uIcc).2, hh 0 left_mem_uIcc⟩

theorem reach_mono {s t : ℝ} {a : Space} (h : (t, a) ∈ reach P) (hs : s ∈ uIcc 0 t) : (s, a) ∈ reach P := by
  obtain ⟨c, h0, hc, hh⟩ := h
  exact ⟨c, h0, hc.mono hs, fun r hr => hh r (uIcc_subset_uIcc left_mem_uIcc hs hr)⟩

theorem move_zero (a : Space) : move P 0 a = a := by
  classical
  rw [move]
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

theorem move_mem (hF : P.region.IsFlux P.field) {t : ℝ} {a : Space} (h : (t, a) ∈ reach P) :
    move P t a ∈ P.region.carrier ∧ move P t a ∉ P.region.held := by
  obtain ⟨c, h0, hc, hh⟩ := h
  simp only at h0 hc hh
  rw [← h0, move_eq hF hc hh]
  exact ⟨(hc t right_mem_uIcc).2, hh t right_mem_uIcc⟩

theorem mem_uIcc_add {s t r : ℝ} (h : r ∈ uIcc 0 (s + t)) : r ∈ uIcc 0 t ∨ r - t ∈ uIcc 0 s := by
  simp only [mem_uIcc] at *
  grind

theorem add_mem_uIcc {s t r : ℝ} (h : r ∈ uIcc 0 s) : r + t ∈ uIcc 0 t ∨ r + t ∈ uIcc 0 (s + t) := by
  simp only [mem_uIcc] at *
  grind

/-- The motion for the time `t` and then for the time `s` is the motion for the time `s + t`. -/
theorem move_add (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {s t : ℝ} {a : Space}
    (h : (t, a) ∈ reach P) : ((s, move P t a) ∈ reach P ↔ (s + t, a) ∈ reach P) ∧
      ((s + t, a) ∈ reach P → move P s (move P t a) = move P (s + t) a) := by
  obtain ⟨φ, K, hφ, -, -, H⟩ := exists_flow_nat hF hb (‖a‖ + ‖move P t a‖ + |s| + |t|)
  have n1 := norm_nonneg a
  have n2 := norm_nonneg (move P t a)
  have n3 := abs_nonneg s
  have n4 := abs_nonneg t
  have n5 := abs_add_le s t
  obtain ⟨i1, e1⟩ := H a t (by linarith) (by linarith)
  obtain ⟨i2, e2⟩ := H a (s + t) (by linarith) (by linarith)
  obtain ⟨i3, e3⟩ := H (move P t a) s (by linarith) (by linarith)
  have h1 := i1.1 h
  have h2 : ∀ r, φ r (move P t a) = φ (r + t) a := fun r => by rw [e1 h, hφ.add]
  have h3 : (s, move P t a) ∈ reach P ↔ (s + t, a) ∈ reach P := by
    rw [i2, i3]
    simp only [h2]
    refine ⟨fun h r hr => ?_, fun h r hr => ?_⟩
    · rcases mem_uIcc_add hr with hr | hr
      · exact h1 r hr
      · simpa using h _ hr
    · rcases add_mem_uIcc (t := t) hr with hr | hr
      · exact h1 _ hr
      · exact h _ hr
  exact ⟨h3, fun h' => by rw [e3 (h3.2 h'), h2, e2 h']⟩

theorem move_neg (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {t : ℝ} {a : Space}
    (h : (t, a) ∈ reach P) : (-t, move P t a) ∈ reach P ∧ move P (-t) (move P t a) = a := by
  have h0 : (-t + t, a) ∈ reach P := by rw [neg_add_cancel]; exact reach_mono h left_mem_uIcc
  obtain ⟨h1, h2⟩ := move_add hF hb (s := -t) h
  refine ⟨h1.2 h0, ?_⟩
  rw [h2 h0, neg_add_cancel, move_zero]

/-- The motion commutes with the periods. -/
theorem move_period (hF : P.region.IsFlux P.field) {t : ℝ} {a p : Space} (hp : p ∈ P.region.periods)
    (h : (t, a) ∈ reach P) : (t, a + p) ∈ reach P ∧ move P t (a + p) = move P t a + p := by
  obtain ⟨c, h0, hc, hh⟩ := h
  simp only at h0 hc hh
  have h1 : IsTraj P (fun s => c s + p) t := fun s hs =>
    ⟨by rw [hF.periodic _ (hc s hs).2 p hp]; exact (hc s hs).1.add_const p, hF.regular.add_mem _ (hc s hs).2 p hp⟩
  have h2 : ∀ s ∈ uIcc 0 t, c s + p ∉ P.region.held := fun s hs h => hh s hs (by
    simpa using hF.regular.held_add_mem _ h _ (neg_mem hp))
  have h3 := mem_reach h1 h2
  have h4 := move_eq hF h1 h2
  simp only [h0] at h3 h4
  refine ⟨h3, ?_⟩
  rw [h4, ← h0, move_eq hF hc hh]

theorem reach_period (hF : P.region.IsFlux P.field) {t : ℝ} {a p : Space} (hp : p ∈ P.region.periods) :
    (t, a + p) ∈ reach P ↔ (t, a) ∈ reach P :=
  ⟨fun h => by simpa using (move_period hF (neg_mem hp) h).1, fun h => (move_period hF hp h).1⟩

/-! ### Measurability -/

theorem measurableSet_traj {φ : ℝ → Space → Space} (hφ : Continuous fun q : ℝ × Space => φ q.1 q.2) {K H : Set Space}
    (hK : IsClosed K) (hH : IsClosed H) :
    MeasurableSet {q : ℝ × Space | ∀ s ∈ uIcc 0 q.1, φ s q.2 ∈ K \ H} := by
  have hc : Continuous fun z : (ℝ × Space) × ℝ => φ (z.2 * z.1.1) z.1.2 :=
    hφ.comp ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))
  have h1 : IsClosed {q : ℝ × Space | ∀ r ∈ Icc (0 : ℝ) 1, φ (r * q.1) q.2 ∈ K} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      hK.preimage (hc.comp (continuous_id.prodMk continuous_const))
  have h2 : IsOpen {q : ℝ × Space | ∀ r ∈ Icc (0 : ℝ) 1, φ (r * q.1) q.2 ∈ Hᶜ} :=
    isOpen_iff_mem_nhds.2 fun q hq => isCompact_Icc.eventually_forall_of_forall_eventually fun r hr =>
      (hH.isOpen_compl.preimage hc).mem_nhds (hq r hr)
  convert h1.measurableSet.inter h2.measurableSet using 1
  ext ⟨t, a⟩
  have h3 : uIcc 0 t = (fun r : ℝ => r * t) '' Icc 0 1 := by
    rw [← segment_eq_uIcc, segment_eq_image']
    simp
  simp only [mem_ofPred_eq, mem_inter_iff, h3, forall_mem_image, mem_sdiff, mem_compl_iff]
  exact ⟨fun h => ⟨fun r hr => (h hr).1, fun r hr => (h hr).2⟩, fun h r hr => ⟨h.1 r hr, h.2 r hr⟩⟩

/-- The pairs `(t, a)` of bounded size. -/
def box (n : ℕ) : Set (ℝ × Space) := {q | |q.1| ≤ n ∧ ‖q.2‖ ≤ n}

theorem measurableSet_box (n : ℕ) : MeasurableSet (box n) := by
  have h1 : IsClosed {q : ℝ × Space | |q.1| ≤ n} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {q : ℝ × Space | ‖q.2‖ ≤ n} := isClosed_le (by fun_prop) continuous_const
  exact (h1.inter h2).measurableSet

theorem exists_mem_box (q : ℝ × Space) : ∃ n : ℕ, q ∈ box n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max |q.1| ‖q.2‖)
  exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩

theorem measurableSet_reach_inter (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (n : ℕ) :
    MeasurableSet (reach P ∩ box n) := by
  obtain ⟨φ, K, hφ, hK, -, H⟩ := exists_flow_nat hF hb n
  convert (measurableSet_traj hφ.contDiff.continuous hK.isClosed hF.regular.isClosed_held).inter
    (measurableSet_box n) using 1
  ext ⟨t, a⟩
  exact and_congr_left fun h => (H a t h.2 h.1).1

theorem measurableSet_reach (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) :
    MeasurableSet (reach P) := by
  have h : reach P = ⋃ n, reach P ∩ box n := by
    rw [← inter_iUnion, eq_comm, inter_eq_left]
    exact fun q _ => mem_iUnion.2 (exists_mem_box q)
  rw [h]
  exact MeasurableSet.iUnion fun n => measurableSet_reach_inter hF hb n

/-- The function `u` along the motion, and zero where the motion is not defined. -/
@[expose] noncomputable def along (P : Plasma) (u : Space → ℝ≥0∞) : ℝ × Space → ℝ≥0∞ :=
  (reach P).indicator fun q => u (move P q.1 q.2)

theorem measurable_along (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    {u : Space → ℝ≥0∞} (hu : Measurable u) : Measurable (along P u) := by
  choose φ K hφ hK hKD H using fun n : ℕ => exists_flow_nat hF hb n
  have h : along P u = fun q => ⨆ n, (reach P ∩ box n).indicator (fun q => u (φ n q.1 q.2)) q := by
    ext ⟨t, a⟩
    by_cases hq : (t, a) ∈ reach P
    · have h1 : ∀ n, (t, a) ∈ box n →
          (reach P ∩ box n).indicator (fun q => u (φ n q.1 q.2)) (t, a) = u (move P t a) := fun n hn => by
        rw [indicator_of_mem (show (t, a) ∈ reach P ∩ box n from ⟨hq, hn⟩), (H n a t hn.2 hn.1).2 hq]
      rw [along, indicator_of_mem hq]
      refine le_antisymm ?_ (iSup_le fun n => ?_)
      · obtain ⟨n, hn⟩ := exists_mem_box (t, a)
        exact (h1 n hn).ge.trans (le_iSup (fun n => (reach P ∩ box n).indicator (fun q => u (φ n q.1 q.2)) (t, a)) n)
      · by_cases hn : (t, a) ∈ box n
        · exact (h1 n hn).le
        · rw [indicator_of_notMem fun h => hn h.2]; exact bot_le
    · rw [along, indicator_of_notMem hq]
      simp only [indicator_of_notMem fun h : (t, a) ∈ reach P ∩ box _ => hq h.1, iSup_const]
  rw [h]
  exact Measurable.iSup fun n =>
    (hu.comp (hφ n).contDiff.continuous.measurable).indicator (measurableSet_reach_inter hF hb n)

/-! ### The motion preserves the volume -/

/-- The points from which the motion is defined up to the time `t`. -/
def sec (P : Plasma) (t : ℝ) : Set Space := {a | (t, a) ∈ reach P}

theorem measurableSet_sec (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (t : ℝ) :
    MeasurableSet (sec P t) := measurable_prodMk_left (measurableSet_reach hF hb)

/-- The change of variables `b = move t a` over one cell. -/
theorem lintegral_move (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (t : ℝ)
    {u : Space → ℝ≥0∞} (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a) :
    ∫⁻ a in P.region.cell ∩ sec P t, u (move P t a) = ∫⁻ b in P.region.cell ∩ sec P (-t), u b := by
  have hG := hF.regular
  have hS : MeasurableSet (P.region.cell ∩ sec P t) := hG.measurableSet_cell.inter (measurableSet_sec hF hb t)
  have hA := measurableSet_sec hF hb (-t)
  have hinv : ∀ a ∈ P.region.cell ∩ sec P t, move P (-t) (move P t a) = a := fun a ha => (move_neg hF hb ha.2).2
  have hinj : InjOn (move P t) (P.region.cell ∩ sec P t) := fun a ha b hb' h => by
    rw [← hinv a ha, h, hinv b hb']
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨φ, K, hφ, -, -, H⟩ := exists_flow_nat hF hb (max R |t|)
  have hH := fun a (ha : a ∈ P.region.cell ∩ sec P t) =>
    H a t ((hR a ha.1).trans (le_max_left _ _)) (le_max_right _ _)
  have hd : ∀ a ∈ P.region.cell ∩ sec P t,
      HasFDerivWithinAt (move P t) (fderiv ℝ (φ t) a) (P.region.cell ∩ sec P t) a := by
    intro a ha
    have h1 : ContDiff ℝ 1 (φ t) := hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)
    exact (h1.differentiable one_ne_zero a).hasFDerivAt.hasFDerivWithinAt.congr
      (fun b hb' => (hH b hb').2 hb'.2) ((hH a ha).2 ha.2)
  have hdet : ∀ a ∈ P.region.cell ∩ sec P t, (fderiv ℝ (φ t) a).det = 1 := fun a ha =>
    hφ.det a t fun s hs => (((hH a ha).1.1 ha.2) s hs).1
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hd hinj u
  have hmeas : MeasurableSet (move P t '' (P.region.cell ∩ sec P t)) :=
    hS.image_of_continuousOn_injOn (fun a ha => (hd a ha).continuousWithinAt) hinj
  have h2 : ∫⁻ a in P.region.cell ∩ sec P t, u (move P t a) =
      ∫⁻ b in move P t '' (P.region.cell ∩ sec P t), u b := by
    rw [h1]
    refine setLIntegral_congr_fun hS fun a ha => ?_
    simp [hdet a ha]
  have himA : move P t '' (P.region.cell ∩ sec P t) ⊆ sec P (-t) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (move_neg hF hb ha.2).1
  set S' := move P t '' (P.region.cell ∩ sec P t) ∪ (P.region.cell \ sec P (-t)) with hS'
  have m1 : MeasurableSet S' := hmeas.union (MeasurableSet.diff hG.measurableSet_cell hA)
  have m2 : S' ⊆ P.region.carrier :=
    union_subset (himA.trans fun a ha => (mem_of_mem_reach ha).1) (sdiff_subset.trans hG.cell_subset)
  have m3 : ∀ b ∈ P.region.carrier, ∃! p : Space, p ∈ P.region.periods ∧ b + p ∈ S' := by
    intro b hbD
    by_cases hbA : b ∈ sec P (-t)
    · have k1 := move_neg hF hb hbA
      rw [neg_neg] at k1
      obtain ⟨p, ⟨hp, hap⟩, hu⟩ := hG.existsUnique_cell (move P (-t) b) (mem_of_mem_reach k1.1).1
      have k2 := move_period hF hp k1.1
      refine ⟨p, ⟨hp, Or.inl ⟨_, ⟨hap, k2.1⟩, by rw [k2.2, k1.2]⟩⟩, ?_⟩
      rintro q ⟨hq, ⟨a, ha, haq⟩ | h⟩
      · refine hu q ⟨hq, ?_⟩
        rw [← (move_period hF hq hbA).2, ← haq, hinv a ha]
        exact ha.1
      · exact absurd ((reach_period hF hq).2 hbA) h.2
    · obtain ⟨p, ⟨hp, hap⟩, hu⟩ := hG.existsUnique_cell b hbD
      refine ⟨p, ⟨hp, Or.inr ⟨hap, fun h => hbA ((reach_period hF hp).1 h)⟩⟩, ?_⟩
      rintro q ⟨hq, h | h⟩
      · exact absurd ((reach_period hF hq).1 (himA h)) hbA
      · exact hu q ⟨hq, h.1⟩
  have := hG.vaddInvariant
  have : Countable P.region.periods := hG.countable_periods.to_subtype
  have d1 := hG.isAddFundamentalDomain m1 m2 m3
  have d2 := hG.isAddFundamentalDomain hG.measurableSet_cell hG.cell_subset hG.existsUnique_cell
  have h3 := d1.setLIntegral_eq d2 ((sec P (-t)).indicator u) (by
    intro p x
    rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
    by_cases hx : x ∈ sec P (-t)
    · rw [indicator_of_mem (show x + (p : Space) ∈ sec P (-t) from (reach_period hF p.2).2 hx),
        indicator_of_mem hx, hper x (mem_of_mem_reach hx).1 p p.2]
    · rw [indicator_of_notMem (show x + (p : Space) ∉ sec P (-t) from fun h => hx ((reach_period hF p.2).1 h)),
        indicator_of_notMem hx])
  rw [Measure.restrict_restrict m1, Measure.restrict_restrict hG.measurableSet_cell,
    inter_eq_self_of_subset_left m2, inter_eq_self_of_subset_left hG.cell_subset, setLIntegral_indicator hA,
    setLIntegral_indicator hA] at h3
  have h4 : sec P (-t) ∩ S' = move P t '' (P.region.cell ∩ sec P t) := by
    ext b
    constructor
    · rintro ⟨h, h' | h'⟩
      exacts [h', absurd h h'.2]
    · exact fun h => ⟨himA h, Or.inl h⟩
  rw [h2, ← h4, h3, inter_comm]

theorem lintegral_along (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (t : ℝ)
    {u : Space → ℝ≥0∞} (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a) :
    ∫⁻ a in P.region.cell, along P u (t, a) = ∫⁻ b in P.region.cell, (sec P (-t)).indicator u b := by
  have h1 : (fun a => along P u (t, a)) = (sec P t).indicator fun a => u (move P t a) := rfl
  rw [h1, setLIntegral_indicator (measurableSet_sec hF hb t), setLIntegral_indicator (measurableSet_sec hF hb (-t)),
    inter_comm, lintegral_move hF hb t hper, inter_comm]

/-! ### The time that a line needs -/

/-- The length of the interval of all times for which the motion from `a` is defined. -/
@[expose] noncomputable def life (P : Plasma) (a : Space) : ℝ≥0∞ := volume {t : ℝ | (t, a) ∈ reach P}

theorem measurable_life (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) :
    Measurable (life P) := measurable_measure_prodMk_right (measurableSet_reach hF hb)

theorem life_move (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {t : ℝ} {a : Space}
    (h : (t, a) ∈ reach P) : life P (move P t a) = life P a := by
  have h1 : {s | (s, move P t a) ∈ reach P} = (fun s => s + t) ⁻¹' {s | (s, a) ∈ reach P} := by
    ext s
    exact (move_add hF hb h).1
  rw [life, h1, measure_preimage_add_right, life]

theorem life_period (hF : P.region.IsFlux P.field) {a p : Space} (hp : p ∈ P.region.periods) :
    life P (a + p) = life P a := by
  simp only [life, reach_period hF hp]

theorem life_neg (a : Space) : volume {t : ℝ | (-t, a) ∈ reach P} = life P a :=
  Measure.measure_preimage_neg volume {t : ℝ | (t, a) ∈ reach P}

/-- The integral of `u` as a sum over the lines on which the motion is defined for a finite time. -/
theorem lintegral_finite_part (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    {u : Space → ℝ≥0∞} (hu : Measurable u)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a) :
    ∫⁻ a in P.region.cell, (∫⁻ t, along P u (t, a)) * (life P a)⁻¹ =
      ∫⁻ b in P.region.cell, u b * (life P b)⁻¹ * life P b := by
  have hl := measurable_life hF hb
  set v : Space → ℝ≥0∞ := fun b => u b * (life P b)⁻¹ with hv
  have hvm : Measurable v := hu.mul hl.inv
  have hvp : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, v (a + p) = v a := fun a ha p hp => by
    simp only [hv, hper a ha p hp, life_period hF hp]
  have h1 : ∀ t a, along P v (t, a) = along P u (t, a) * (life P a)⁻¹ := fun t a => by
    by_cases h : (t, a) ∈ reach P
    · simp only [along, indicator_of_mem h, hv, life_move hF hb h]
    · simp only [along, indicator_of_notMem h, zero_mul]
  have hR : MeasurableSet {q : ℝ × Space | (-q.1, q.2) ∈ reach P} :=
    (measurable_fst.neg.prodMk measurable_snd) (measurableSet_reach hF hb)
  calc ∫⁻ a in P.region.cell, (∫⁻ t, along P u (t, a)) * (life P a)⁻¹
      = ∫⁻ a in P.region.cell, ∫⁻ t, along P v (t, a) := by
        refine lintegral_congr fun a => ?_
        have h3 : Measurable fun t : ℝ => along P u (t, a) := (measurable_along hF hb hu).comp measurable_prodMk_right
        simp only [h1]
        rw [lintegral_mul_const _ h3]
    _ = ∫⁻ t, ∫⁻ a in P.region.cell, along P v (t, a) :=
        lintegral_lintegral_swap ((measurable_along hF hb hvm).comp measurable_swap).aemeasurable
    _ = ∫⁻ t, ∫⁻ b in P.region.cell, (sec P (-t)).indicator v b :=
        lintegral_congr fun t => lintegral_along hF hb t hvp
    _ = ∫⁻ b in P.region.cell, ∫⁻ t, (sec P (-t)).indicator v b :=
        lintegral_lintegral_swap (((hvm.comp measurable_snd).indicator hR).aemeasurable)
    _ = ∫⁻ b in P.region.cell, u b * (life P b)⁻¹ * life P b := by
        refine lintegral_congr fun b => ?_
        have h2 : (fun t => (sec P (-t)).indicator v b) = {t : ℝ | (-t, b) ∈ reach P}.indicator fun _ => v b := rfl
        have h3 : MeasurableSet {t : ℝ | (-t, b) ∈ reach P} := measurable_prodMk_right (y := b) hR
        rw [h2, lintegral_indicator_const h3, life_neg]

/-- The mean value of `u` along the motion has the same integral as `u`, if `u` vanishes where the motion is not
defined for all times. -/
theorem lintegral_infinite_part (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    {u : Space → ℝ≥0∞} (hu : Measurable u)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a)
    (hz : ∀ᵐ b ∂volume.restrict P.region.cell, u b ≠ 0 → ∀ t, (t, b) ∈ reach P) (n : ℕ) :
    ∫⁻ a in P.region.cell, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℕ), along P u (t, a) =
      ∫⁻ b in P.region.cell, u b := by
  have hm := measurable_along hF hb hu
  have h1 : ∀ t : ℝ, ∫⁻ a in P.region.cell, along P u (t, a) = ∫⁻ b in P.region.cell, u b := fun t => by
    rw [lintegral_along hF hb t hper]
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with b hz
    by_cases h : u b = 0
    · rw [h, indicator_apply_eq_zero]
      exact fun _ => h
    · exact indicator_of_mem (show b ∈ sec P (-t) from hz h (-t)) u
  have h2 : Measurable (Function.uncurry fun (a : Space) (t : ℝ) => along P u (t, a)) := hm.comp measurable_swap
  rw [lintegral_const_mul _ h2.lintegral_prod_right, lintegral_lintegral_swap h2.aemeasurable]
  simp only [h1, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_natCast]
  rw [mul_comm (∫⁻ b in P.region.cell, u b), ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-! ### Tied lines -/

/-- A field line, started from its point `c s`, is a trajectory. -/
theorem isTraj_of_isLine {c : ℝ → Space} {T s t : ℝ} (hc : P.IsLine c T) (hs : s ∈ Icc 0 T)
    (hst : s + t ∈ Icc 0 T) : IsTraj P (fun r => c (s + r)) t := by
  have hm : MapsTo (fun r => s + r) (uIcc 0 t) (Icc 0 T) := fun r hr => by
    rw [mem_uIcc] at hr
    simp only [mem_Icc] at *
    constructor <;> rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hs.1, hs.2, hst.1, hst.2]
  intro r hr
  refine ⟨?_, hc.mem _ (hm hr)⟩
  have h1 := (hc.hasDerivWithinAt (s + r) (hm hr)).scomp r ((hasDerivAt_id r).const_add s).hasDerivWithinAt hm
  simpa [Function.comp_def] using h1

/-- A trajectory that meets a held wall ends there. -/
theorem notMem_reach (hF : P.region.IsFlux P.field) {c : ℝ → Space} {t : ℝ} (hc : IsTraj P c t)
    (h : c t ∈ P.region.held) : (t, c 0) ∉ reach P := by
  rintro ⟨d, hd0, hd, hh⟩
  exact hh t right_mem_uIcc (by rw [hd.unique hF hc hd0 t right_mem_uIcc]; exact h)

/-- On a line between held walls the motion is defined until the line ends. -/
theorem reach_of_tied (hF : P.region.IsFlux P.field) {c : ℝ → Space} {T s : ℝ} (hc : P.IsLine c T)
    (h0 : c 0 ∈ P.region.held) (hT : c T ∈ P.region.held) (hs : s ∈ Ioo 0 T) (t : ℝ) :
    ((t, c s) ∈ reach P ↔ t ∈ Ioo (-s) (T - s)) ∧ (t ∈ Ioo (-s) (T - s) → move P t (c s) = c (s + t)) := by
  have key : t ∈ Ioo (-s) (T - s) → (t, c s) ∈ reach P ∧ move P t (c s) = c (s + t) := by
    intro ht
    have h1 : IsTraj P (fun r => c (s + r)) t :=
      isTraj_of_isLine hc (Ioo_subset_Icc_self hs) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : ∀ r ∈ uIcc 0 t, c (s + r) ∉ P.region.held := fun r hr => by
      refine hc.inner_notMem_held _ ?_
      rw [mem_uIcc] at hr
      constructor <;> rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have h3 := mem_reach h1 h2
    have h4 := move_eq hF h1 h2
    simp only [add_zero] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨⟨fun h => ?_, fun h => (key h).1⟩, fun h => (key h).2⟩
  refine ⟨?_, ?_⟩
  · by_contra h'
    have h1 : (-s, c s) ∈ reach P := reach_mono h (by rw [mem_uIcc]; right; constructor <;> linarith [hs.1])
    have h2 := notMem_reach hF (isTraj_of_isLine (s := s) (t := -s) hc (Ioo_subset_Icc_self hs)
      (by rw [add_neg_cancel]; exact ⟨le_rfl, hc.pos.le⟩)) (by simpa using h0)
    simp only [add_zero] at h2
    exact h2 h1
  · by_contra h'
    have h1 : (T - s, c s) ∈ reach P := reach_mono h (by rw [mem_uIcc]; left; constructor <;> linarith [hs.2])
    have h2 := notMem_reach hF (isTraj_of_isLine (s := s) (t := T - s) hc (Ioo_subset_Icc_self hs)
      (by rw [add_sub_cancel]; exact ⟨hc.pos.le, le_rfl⟩)) (by simpa using hT)
    simp only [add_zero] at h2
    exact h2 h1

theorem life_of_tied (hF : P.region.IsFlux P.field) {c : ℝ → Space} {T s : ℝ} (hc : P.IsLine c T)
    (h0 : c 0 ∈ P.region.held) (hT : c T ∈ P.region.held) (hs : s ∈ Ioo 0 T) :
    life P (c s) = ENNReal.ofReal T := by
  have h1 : {t | (t, c s) ∈ reach P} = Ioo (-s) (T - s) := by
    ext t
    exact (reach_of_tied hF hc h0 hT hs t).1
  rw [life, h1, Real.volume_Ioo]
  congr 1
  ring

theorem lintegral_of_tied (hF : P.region.IsFlux P.field) {c : ℝ → Space} {T s : ℝ} (hc : P.IsLine c T)
    (h0 : c 0 ∈ P.region.held) (hT : c T ∈ P.region.held) (hs : s ∈ Ioo 0 T) (u : Space → ℝ≥0∞) :
    ∫⁻ t, along P u (t, c s) = ∫⁻ t in Icc 0 T, u (c t) := by
  have h1 : ∀ t, along P u (t, c s) = (Ioo 0 T).indicator (fun t => u (c t)) (s + t) := by
    intro t
    obtain ⟨h1, h2⟩ := reach_of_tied hF hc h0 hT hs t
    have h3 : s + t ∈ Ioo 0 T ↔ t ∈ Ioo (-s) (T - s) := by
      simp only [mem_Ioo]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Ioo (-s) (T - s)
    · rw [along, indicator_of_mem (h1.2 ht), indicator_of_mem (h3.2 ht), h2 ht]
    · rw [along, indicator_of_notMem (fun h => ht (h1.1 h)), indicator_of_notMem (fun h => ht (h3.1 h))]
  simp only [h1]
  rw [lintegral_add_left_eq_self (fun t => (Ioo 0 T).indicator (fun t => u (c t)) t) s,
    lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Icc]

/-! ### Closed lines -/

theorem reach_iterate (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {a p : Space} {T : ℝ}
    (hp : p ∈ P.region.periods) (h : (T, a) ∈ reach P) (hm : move P T a = a + p) (k : ℕ) :
    (k * T, a) ∈ reach P := by
  induction k with
  | zero => simpa using reach_mono h left_mem_uIcc
  | succ k ih =>
    have h1 : (k * T, move P T a) ∈ reach P := by rw [hm]; exact (move_period hF hp ih).1
    have h2 := (move_add hF hb h).1.1 h1
    convert h2 using 2
    push_cast
    ring

/-- On a closed line the motion is defined for all times and repeats itself after the time `T`, up to a period. -/
theorem reach_of_closed (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {c : ℝ → Space}
    {T : ℝ} (hc : P.IsLine c T) (h0 : c 0 ∉ P.region.held) (hT : c T - c 0 ∈ P.region.periods) :
    (∀ t, (t, c 0) ∈ reach P) ∧ (∀ t ∈ Icc 0 T, move P t (c 0) = c t) ∧
      ∀ t, move P (t + T) (c 0) = move P t (c 0) + (c T - c 0) := by
  have h1 : ∀ t ∈ Icc 0 T, c t ∉ P.region.held := by
    intro t ht h
    rcases eq_or_lt_of_le ht.1 with h2 | h2
    · exact h0 (h2 ▸ h)
    rcases eq_or_lt_of_le ht.2 with h3 | h3
    · rw [h3] at h
      exact h0 (by simpa using hF.regular.held_add_mem _ h _ (neg_mem hT))
    · exact hc.inner_notMem_held t ⟨h2, h3⟩ h
  have h2 : ∀ t ∈ Icc 0 T, IsTraj P c t ∧ ∀ s ∈ uIcc 0 t, c s ∉ P.region.held := by
    intro t ht
    refine ⟨by simpa using isTraj_of_isLine (s := 0) (t := t) hc ⟨le_rfl, hc.pos.le⟩ (by simpa using ht), ?_⟩
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact h1 s ⟨hs.1, hs.2.trans ht.2⟩
  have h3 : ∀ t ∈ Icc 0 T, move P t (c 0) = c t := fun t ht => move_eq hF (h2 t ht).1 (h2 t ht).2
  have hTT : T ∈ Icc 0 T := ⟨hc.pos.le, le_rfl⟩
  have h4 : (T, c 0) ∈ reach P := mem_reach (h2 T hTT).1 (h2 T hTT).2
  have h5 : move P T (c 0) = c 0 + (c T - c 0) := by rw [h3 T hTT]; abel
  have h6 : (-T, c 0) ∈ reach P ∧ move P (-T) (c 0) = c 0 + -(c T - c 0) := by
    obtain ⟨k1, k2⟩ := move_neg hF hb h4
    rw [h5] at k1 k2
    obtain ⟨k3, k4⟩ := move_period hF (neg_mem hT) k1
    rw [add_neg_cancel_right] at k3 k4
    exact ⟨k3, by rw [k4, k2]⟩
  have h7 : ∀ t, (t, c 0) ∈ reach P := by
    intro t
    obtain ⟨k, hk⟩ := exists_nat_ge (|t| / T)
    rw [div_le_iff₀ hc.pos] at hk
    rcases le_total 0 t with ht | ht
    · refine reach_mono (reach_iterate hF hb hT h4 h5 k) ?_
      rw [abs_of_nonneg ht] at hk
      rw [mem_uIcc]
      exact Or.inl ⟨ht, hk⟩
    · refine reach_mono (reach_iterate hF hb (neg_mem hT) h6.1 h6.2 k) ?_
      rw [abs_of_nonpos ht] at hk
      rw [mem_uIcc]
      exact Or.inr ⟨by linarith, ht⟩
  refine ⟨h7, h3, fun t => ?_⟩
  rw [← (move_add hF hb h4).2 (h7 _), h5, (move_period hF hT (h7 t)).2]

/-- The integral of a periodic function over `k` periods is at most `k` times the integral over one period. -/
theorem lintegral_periods_le {U : ℝ → ℝ≥0∞} {T : ℝ} (hU : ∀ t, U (t + T) = U t) (k : ℕ) :
    ∫⁻ t in Ioc 0 (k * T), U t ≤ k * ∫⁻ t in Ioc 0 T, U t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Ioc 0 (((k + 1 : ℕ) : ℝ) * T) ⊆ Ioc 0 T ∪ Ioc T (((k + 1 : ℕ) : ℝ) * T) := fun t ht => by
      rcases le_or_gt t T with h | h
      exacts [Or.inl ⟨ht.1, h⟩, Or.inr ⟨h, ht.2⟩]
    have h2 : ∫⁻ t in Ioc T (((k + 1 : ℕ) : ℝ) * T), U t = ∫⁻ t in Ioc 0 (k * T), U t := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_right_eq_self _ T]
      refine lintegral_congr fun t => ?_
      have h3 : t + T ∈ Ioc T (((k + 1 : ℕ) : ℝ) * T) ↔ t ∈ Ioc 0 (k * T) := by
        push_cast
        simp only [mem_Ioc]
        constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
      by_cases ht : t ∈ Ioc 0 (k * T)
      · rw [indicator_of_mem ht, indicator_of_mem (h3.2 ht), hU]
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (h3.1 h))]
    calc ∫⁻ t in Ioc 0 (((k + 1 : ℕ) : ℝ) * T), U t
        ≤ (∫⁻ t in Ioc 0 T, U t) + ∫⁻ t in Ioc T (((k + 1 : ℕ) : ℝ) * T), U t :=
          (lintegral_mono_set h1).trans (lintegral_union_le _ _ _)
      _ ≤ (∫⁻ t in Ioc 0 T, U t) + k * ∫⁻ t in Ioc 0 T, U t := by rw [h2]; gcongr
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Ioc 0 T, U t := by push_cast; ring

/-- The mean value of `u` along the motion over a long time is almost at most the mean value over the closed line. -/
theorem mean_of_closed (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {c : ℝ → Space}
    {T s : ℝ} (hc : P.IsLine c T) (h0 : c 0 ∉ P.region.held) (hT : c T - c 0 ∈ P.region.periods) (hs : s ∈ Icc 0 T)
    {u : Space → ℝ≥0∞} (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℕ), along P u (t, c s) ≤
      ENNReal.ofReal (1 / T + 2 / (n + 1 : ℕ)) * ∫⁻ t in Icc 0 T, u (c t) := by
  obtain ⟨h1, h2, h3⟩ := reach_of_closed hF hb hc h0 hT
  have hTp := hc.pos
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hNp : 0 < N := by rw [hN]; positivity
  set U : ℝ → ℝ≥0∞ := fun t => u (move P t (c 0)) with hUd
  have hU : ∀ t, U (t + T) = U t := fun t => by
    simp only [hUd, h3, hper _ (move_mem hF (h1 t)).1 _ hT]
  have h4 : ∀ t, along P u (t, c s) = U (t + s) := fun t => by
    have h5 := move_add hF hb (h1 s) (s := t)
    rw [h2 s hs] at h5
    rw [along, indicator_of_mem (h5.1.2 (h1 _))]
    simp only [hUd, h5.2 (h1 _)]
  set k : ℕ := ⌈N / T⌉₊ + 1 with hk
  have k1 : N + T ≤ k * T := by
    have := Nat.le_ceil (N / T)
    rw [div_le_iff₀ hTp] at this
    rw [hk]
    push_cast
    linarith
  have k2 : (k : ℝ) ≤ N / T + 2 := by
    have := (Nat.ceil_lt_add_one (div_nonneg hNp.le hTp.le)).le
    rw [hk]
    push_cast
    linarith
  have h5 : ∫⁻ t in Ioc 0 N, along P u (t, c s) ≤ ∫⁻ t in Ioc 0 (k * T), U t := by
    simp only [h4]
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc 0 (k * T)).indicator U) s]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Ioc 0 N
    · have h6 : t + s ∈ Ioc 0 (k * T) := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      rw [indicator_of_mem ht, indicator_of_mem h6]
    · rw [indicator_of_notMem ht]
      exact bot_le
  have h6 : ∫⁻ t in Ioc 0 T, U t = ∫⁻ t in Icc 0 T, u (c t) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [hUd, h2 t (Ioc_subset_Icc_self ht)]
  have h7 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * k ≤ ENNReal.ofReal (1 / T + 2 / N) := by
    rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_natCast k, ← hN, ← ENNReal.ofReal_inv_of_pos hNp,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hNp.le)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left k2 (inv_nonneg.2 hNp.le)).trans_eq ?_)
    field_simp
  calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc 0 N, along P u (t, c s)
      ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (k * ∫⁻ t in Icc 0 T, u (c t)) := by
        gcongr
        rw [← h6]
        exact h5.trans (lintegral_periods_le hU k)
    _ ≤ _ := by rw [← mul_assoc]; gcongr

/-! ### The sum over the lines -/

/-- If a line through almost every point `a` of the cell has a mean value of `u` that is at most `g a`, then
`∫ u da ≤ ∫ g da`. -/
theorem lintegral_le_of_lines (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    {u : Space → ℝ≥0∞} (hu : Measurable u) {M : ℝ≥0∞} (hM : M ≠ ⊤) (huM : ∀ a, u a ≤ M)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a) {g : Space → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ᵐ a ∂volume.restrict P.region.cell, ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T ∧
      (∫⁻ t in Icc 0 T, u (c t)) * (ENNReal.ofReal T)⁻¹ ≤ g a) :
    ∫⁻ a in P.region.cell, u a ≤ ∫⁻ a in P.region.cell, g a := by
  have hG := hF.regular
  have hl := measurable_life hF hb
  set L : Set Space := {a | life P a ≠ ⊤} with hL
  have hLm : MeasurableSet L := (hl (measurableSet_singleton ⊤)).compl
  have hvol : volume P.region.cell ≠ ⊤ := hb.measure_lt_top.ne
  -- almost every point lies on a tied line, where the time is finite, or on a closed line
  have key : ∀ᵐ a ∂volume.restrict P.region.cell,
      (life P a ≠ 0 ∧ a ∈ L ∧ (∫⁻ t, along P u (t, a)) * (life P a)⁻¹ ≤ g a) ∨
      (a ∉ L ∧ (∀ t, (t, a) ∈ reach P) ∧ ∃ T F, 0 < T ∧ F ≠ ⊤ ∧ F * (ENNReal.ofReal T)⁻¹ ≤ g a ∧ ∀ n : ℕ,
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℕ), along P u (t, a) ≤
          ENNReal.ofReal (1 / T + 2 / (n + 1 : ℕ)) * F) := by
    have hh : ∀ᵐ a ∂volume.restrict P.region.cell, a ∉ P.region.held :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_mono_null hG.held_subset hG.volume_frontier))
    filter_upwards [h, hh] with a ⟨c, T, hc, ⟨s, hs, hsa⟩, hle⟩ hah
    subst hsa
    rcases hc.ends with ⟨h0, hT⟩ | ⟨h0, hT, -⟩
    · have hs' : s ∈ Ioo 0 T := by
        refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
        · rintro rfl; exact hah h0
        · rintro rfl; exact hah hT
      left
      have h1 := life_of_tied hF hc h0 hT hs'
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; exact (ENNReal.ofReal_pos.2 hc.pos).ne'
      · rw [hL, mem_ofPred_eq, h1]; exact ENNReal.ofReal_ne_top
      · rw [h1, lintegral_of_tied hF hc h0 hT hs']; exact hle
    · right
      obtain ⟨h1, h2, -⟩ := reach_of_closed hF hb hc h0 hT
      have h3 : ∀ t, (t, c s) ∈ reach P := fun t => by
        rw [← h2 s hs]
        exact (move_add hF hb (h1 s)).1.2 (h1 _)
      refine ⟨?_, h3, T, ∫⁻ t in Icc 0 T, u (c t), hc.pos, ?_, hle, mean_of_closed hF hb hc h0 hT hs hper⟩
      · rw [hL, mem_ofPred_eq, not_not, life]
        have h4 : {t | (t, c s) ∈ reach P} = univ := eq_univ_of_forall h3
        rw [h4, Real.volume_univ]
      · refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => M) fun t => huM _)
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
        exact ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top
  -- the tied lines
  have part1 : ∫⁻ a in P.region.cell, L.indicator u a ≤ ∫⁻ a in P.region.cell, L.indicator g a := by
    calc ∫⁻ a in P.region.cell, L.indicator u a
        ≤ ∫⁻ a in P.region.cell, u a * (life P a)⁻¹ * life P a := by
          refine lintegral_mono_ae ?_
          filter_upwards [key] with a ha
          rcases ha with ⟨h1, h2, -⟩ | ⟨h1, -⟩
          · rw [indicator_of_mem h2, mul_assoc, ENNReal.inv_mul_cancel h1 h2, mul_one]
          · rw [indicator_of_notMem h1]; exact bot_le
      _ = ∫⁻ a in P.region.cell, (∫⁻ t, along P u (t, a)) * (life P a)⁻¹ :=
          (lintegral_finite_part hF hb hu hper).symm
      _ ≤ ∫⁻ a in P.region.cell, L.indicator g a := by
          refine lintegral_mono_ae ?_
          filter_upwards [key] with a ha
          rcases ha with ⟨-, h2, h3⟩ | ⟨h1, -⟩
          · rwa [indicator_of_mem h2]
          · have h2 : life P a = ⊤ := by simpa [hL] using h1
            simp [h2]
  -- the closed lines
  have part2 : ∫⁻ a in P.region.cell, Lᶜ.indicator u a ≤ ∫⁻ a in P.region.cell, Lᶜ.indicator g a := by
    set v := Lᶜ.indicator u with hv
    have hvm : Measurable v := hu.indicator hLm.compl
    have hvM : ∀ a, v a ≤ M := fun a => (indicator_le_self _ _ a).trans (huM a)
    have hvp : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, v (a + p) = v a := by
      intro a ha p hp
      have h1 : a + p ∈ Lᶜ ↔ a ∈ Lᶜ := by simp only [hL, mem_compl_iff, mem_ofPred_eq, life_period hF hp]
      by_cases h2 : a ∈ Lᶜ
      · rw [hv, indicator_of_mem h2, indicator_of_mem (h1.2 h2), hper a ha p hp]
      · rw [hv, indicator_of_notMem h2, indicator_of_notMem (fun h => h2 (h1.1 h))]
    have hz : ∀ᵐ b ∂volume.restrict P.region.cell, v b ≠ 0 → ∀ t, (t, b) ∈ reach P := by
      filter_upwards [key] with b hb' hvb
      rcases hb' with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
      · exact absurd (indicator_of_notMem (fun h : b ∈ Lᶜ => h h2) u) hvb
      · exact h2
    set m : ℕ → Space → ℝ≥0∞ := fun n a =>
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℕ), along P v (t, a) with hm
    have hvu : ∀ q, along P v q ≤ along P u q := fun q =>
      indicator_le_indicator (indicator_le_self _ _ _)
    have m1 : ∀ n, Measurable (m n) := fun n => by
      have h2 : Measurable (Function.uncurry fun (a : Space) (t : ℝ) => along P v (t, a)) :=
        (measurable_along hF hb hvm).comp measurable_swap
      exact h2.lintegral_prod_right.const_mul _
    have m2 : ∀ n a, m n a ≤ M := fun n a => by
      have h1 : ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℕ), along P v (t, a) ≤ M * (n + 1 : ℕ) := by
        refine (lintegral_mono (g := fun _ => M) fun t => ?_).trans_eq ?_
        · exact (indicator_le_self _ _ _).trans (hvM _)
        · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_natCast]
      calc m n a ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (M * (n + 1 : ℕ)) := by simp only [hm]; gcongr
        _ = M := by
          rw [mul_comm M, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    have m3 : ∀ n, ∫⁻ a in P.region.cell, m n a = ∫⁻ a in P.region.cell, v a :=
      lintegral_infinite_part hF hb hvm hvp hz
    have m4 : ∀ᵐ a ∂volume.restrict P.region.cell,
        Filter.limsup (fun n => m n a) Filter.atTop ≤ Lᶜ.indicator g a := by
      filter_upwards [key] with a ha
      rcases ha with ⟨-, h2, -⟩ | ⟨h1, h2, T, F, hT, hFt, hFg, hmean⟩
      · have h3 : ∀ n, m n a = 0 := fun n => by
          have h4 : ∀ t, along P v (t, a) = 0 := fun t => by
            by_cases ht : (t, a) ∈ reach P
            · have h5 : move P t a ∉ Lᶜ := by
                simp only [hL, mem_compl_iff, mem_ofPred_eq, life_move hF hb ht, not_not]
                exact h2
              rw [along, indicator_of_mem ht]
              exact indicator_of_notMem h5 u
            · rw [along, indicator_of_notMem ht]
          simp only [hm, h4, lintegral_zero, mul_zero]
        simp only [h3, Filter.limsup_const]
        exact bot_le
      · rw [indicator_of_mem (show a ∈ Lᶜ from h1)]
        have h3 : ∀ n, m n a ≤ ENNReal.ofReal (1 / T + 2 / (n + 1 : ℕ)) * F := fun n =>
          le_trans (by simp only [hm]; gcongr; exact hvu _) (hmean n)
        have h4 : Filter.Tendsto (fun n : ℕ => 1 / T + 2 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds (1 / T + 0)) :=
          tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
        have h5 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h4) (Or.inr hFt)
        calc Filter.limsup (fun n => m n a) Filter.atTop
            ≤ Filter.limsup (fun n : ℕ => ENNReal.ofReal (1 / T + 2 / (n + 1 : ℕ)) * F) Filter.atTop :=
              Filter.limsup_le_limsup (Filter.Eventually.of_forall h3)
          _ = ENNReal.ofReal (1 / T + 0) * F := h5.limsup_eq
          _ = F * (ENNReal.ofReal T)⁻¹ := by
              rw [add_zero, one_div, ENNReal.ofReal_inv_of_pos hT, mul_comm]
          _ ≤ g a := hFg
    have m5 := limsup_lintegral_le (μ := volume.restrict P.region.cell) (f := m) (fun _ => M) m1
      (fun n => Filter.Eventually.of_forall (m2 n)) (by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_ne_top hM hvol)
    simp only [m3, Filter.limsup_const] at m5
    exact m5.trans (lintegral_mono_ae m4)
  have split : ∀ f : Space → ℝ≥0∞, Measurable f → ∫⁻ a in P.region.cell, f a =
      (∫⁻ a in P.region.cell, L.indicator f a) + ∫⁻ a in P.region.cell, Lᶜ.indicator f a := fun f hf => by
    rw [← lintegral_add_left (hf.indicator hLm)]
    exact lintegral_congr fun a => (congrFun (indicator_self_add_compl L f) a).symm
  rw [split u hu, split g hg]
  exact add_le_add part1 part2

/-- The common form of the two theorems below. -/
theorem neg_integral_le_of_ae_lines (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    {f : Space → ℝ} (hf : ContinuousOn f P.region.carrier)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, f (a + p) = f a) {g : Space → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ᵐ a ∂volume.restrict P.region.cell, ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T ∧
      ENNReal.ofReal (-(∫ t in (0 : ℝ)..T, f (c t)) / T) ≤ g a) :
    ENNReal.ofReal (-∫ a in P.region.cell, f a) ≤ ∫⁻ a in P.region.cell, g a := by
  classical
  have hG := hF.regular
  obtain ⟨M, hM0, hM⟩ := exists_bound hG hb hf hper
  have hvol : volume P.region.cell ≠ ⊤ := hb.measure_lt_top.ne
  have hfM : ∀ a ∈ P.region.carrier, 0 ≤ M - f a ∧ M - f a ≤ 2 * M := fun a ha => by
    have := abs_le.1 (Real.norm_eq_abs (f a) ▸ hM a ha)
    constructor <;> linarith [this.1, this.2]
  set v : Space → ℝ := P.region.carrier.piecewise (fun a => M - f a) fun _ => 0 with hv
  have hvm : Measurable v :=
    (continuousOn_const.sub hf).measurable_piecewise continuousOn_const hG.measurableSet_carrier
  have hvD : ∀ a ∈ P.region.carrier, v a = M - f a := fun a ha => piecewise_eq_of_mem _ _ _ ha
  have hvM : ∀ a, v a ≤ 2 * M := fun a => by
    by_cases ha : a ∈ P.region.carrier
    · rw [hvD a ha]; exact (hfM a ha).2
    · rw [hv, piecewise_eq_of_notMem _ _ _ ha]; positivity
  have h1 := lintegral_le_of_lines hF hb (u := fun a => ENNReal.ofReal (v a)) hvm.ennreal_ofReal
    (M := ENNReal.ofReal (2 * M)) ENNReal.ofReal_ne_top (fun a => ENNReal.ofReal_le_ofReal (hvM a))
    (fun a ha p hp => by simp only [hvD a ha, hvD _ (hG.add_mem a ha p hp), hper a ha p hp])
    (g := fun a => ENNReal.ofReal M + g a) (measurable_const.add hg) (by
      filter_upwards [h] with a ⟨c, T, hc, haT, hle⟩
      refine ⟨c, T, hc, haT, ?_⟩
      have hT := hc.pos
      have hcc : ContinuousOn c (Icc 0 T) := fun t ht => (hc.hasDerivWithinAt t ht).continuousWithinAt
      have hfc : ContinuousOn (fun t => f (c t)) (Icc 0 T) := hf.comp hcc hc.mem
      have i1 : IntegrableOn (fun t => M - f (c t)) (Icc 0 T) := (continuousOn_const.sub hfc).integrableOn_Icc
      have h2 : ∫⁻ t in Icc 0 T, ENNReal.ofReal (v (c t)) = ENNReal.ofReal (M * T - ∫ t in (0 : ℝ)..T, f (c t)) := by
        rw [setLIntegral_congr_fun (g := fun t => ENNReal.ofReal (M - f (c t))) measurableSet_Icc
            fun t ht => by simp only [hvD _ (hc.mem t ht)], ← ofReal_integral_eq_lintegral_ofReal i1
            ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht => (hfM _ (hc.mem t ht)).1)),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_sub intervalIntegrable_const
            (hfc.intervalIntegrable_of_Icc hT.le), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [h2, ← ENNReal.ofReal_inv_of_pos hT, ← ENNReal.ofReal_mul' (inv_nonneg.2 hT.le)]
      have h3 : (M * T - ∫ t in (0 : ℝ)..T, f (c t)) * T⁻¹ = M + -(∫ t in (0 : ℝ)..T, f (c t)) / T := by
        field_simp
        ring
      rw [h3]
      exact ENNReal.ofReal_add_le.trans (by gcongr))
  have i1 : IntegrableOn f P.region.cell := hG.integrableOn_cell hb hf
  have i2 : IntegrableOn (fun _ : Space => M) P.region.cell := integrableOn_const hvol
  have i3 : IntegrableOn (fun a => M - f a) P.region.cell := i2.sub i1
  have h2 : ∫⁻ a in P.region.cell, ENNReal.ofReal (v a) =
      ENNReal.ofReal (M * volume.real P.region.cell - ∫ a in P.region.cell, f a) := by
    rw [setLIntegral_congr_fun (g := fun a => ENNReal.ofReal (M - f a)) hG.measurableSet_cell
        fun a ha => by simp only [hvD _ (hG.cell_subset ha)],
      ← ofReal_integral_eq_lintegral_ofReal i3 ((ae_restrict_iff' hG.measurableSet_cell).2
        (Filter.Eventually.of_forall fun a ha => (hfM _ (hG.cell_subset ha)).1)), integral_sub i2 i1,
      setIntegral_const, smul_eq_mul, mul_comm]
  have h3 : ∫⁻ a in P.region.cell, (ENNReal.ofReal M + g a) =
      ENNReal.ofReal (M * volume.real P.region.cell) + ∫⁻ a in P.region.cell, g a := by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.ofReal_mul hM0, Measure.real, ENNReal.ofReal_toReal hvol]
  rw [h2, h3] at h1
  by_cases hgt : ∫⁻ a in P.region.cell, g a = ⊤
  · rw [hgt]; exact le_top
  have hV : 0 ≤ M * volume.real P.region.cell := mul_nonneg hM0 measureReal_nonneg
  rw [← ENNReal.ofReal_toReal hgt, ← ENNReal.ofReal_add hV ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hV ENNReal.toReal_nonneg)] at h1
  rw [← ENNReal.ofReal_toReal hgt]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end FieldLines

variable {P : Plasma}

/-- If `∫_0^T f(c(t)) dt ≥ 0` for a field line through almost every point, then `∫ f da ≥ 0`. -/
theorem integral_nonneg_of_lines (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    {f : Space → ℝ} (hf : ContinuousOn f P.region.carrier)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, f (a + p) = f a)
    (h : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T ∧
      0 ≤ ∫ t in (0 : ℝ)..T, f (c t)) :
    0 ≤ ∫ a in P.region.cell, f a := by
  have h1 := FieldLines.neg_integral_le_of_ae_lines hF hb hf hper (g := fun _ => 0) measurable_const (by
    filter_upwards [ae_mono (Measure.restrict_mono hF.regular.cell_subset le_rfl) h] with a ⟨c, T, hc, ha, h0⟩
    exact ⟨c, T, hc, ha, (ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.pos.le)).le⟩)
  rw [lintegral_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- If a measurable function `g` is at least `-(1/T) ∫_0^T f(c(t)) dt` for every field line through every point, and
almost every point lies on a line, then `-∫ f da ≤ ∫ g da`. -/
theorem neg_integral_le_of_lines (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    (hL : P.LinesClose) {f : Space → ℝ} (hf : ContinuousOn f P.region.carrier)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, f (a + p) = f a) {g : Space → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ a ∈ P.region.cell, ∀ c T, P.IsLine c T → a ∈ c '' Icc 0 T →
      ENNReal.ofReal (-(∫ t in (0 : ℝ)..T, f (c t)) / T) ≤ g a) :
    ENNReal.ofReal (-∫ a in P.region.cell, f a) ≤ ∫⁻ a in P.region.cell, g a := by
  refine FieldLines.neg_integral_le_of_ae_lines hF hb hf hper hg ?_
  filter_upwards [ae_mono (Measure.restrict_mono hF.regular.cell_subset le_rfl) hL,
    ae_restrict_mem hF.regular.measurableSet_cell] with a ⟨c, T, hc, ha⟩ haC
  exact ⟨c, T, hc, ha, h a haC c T hc ha⟩

end PlasmaEnergy
