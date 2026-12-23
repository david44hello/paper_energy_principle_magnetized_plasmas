-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LemmaOne

public section

/-!
# The flow of a divergence-free field near a compact set

A bounded Lipschitz field on a Banach space has a global flow (Picard-Lindelöf). For a smooth field with compact support
the derivative of the flow with respect to the starting point is found as a component of the flow of an extended
field, first for small times; the group property gives all times. The Jacobian determinant `J` of the flow obeys
`J' = (div B) J`.
-/

open scoped ContDiff NNReal Topology
open Set

namespace PlasmaEnergy

namespace FieldFlow

section Global

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : F → F} {L : ℝ≥0} {φ : ℝ → F → F}

/-- `φ` is the global flow of the field `W`. -/
structure IsFlow (W : F → F) (φ : ℝ → F → F) : Prop where
  zero : ∀ a, φ 0 a = a
  deriv : ∀ a t, HasDerivAt (fun r => φ r a) (W (φ t a)) t

/-- Two solutions on an open interval that agree at one time are equal. -/
theorem eqOn_Ioo (hW : LipschitzWith L W) {c d : ℝ → F} {t₀ T₁ T₂ : ℝ} (h0 : t₀ ∈ Ioo T₁ T₂)
    (hc : ∀ t ∈ Ioo T₁ T₂, HasDerivAt c (W (c t)) t) (hd : ∀ t ∈ Ioo T₁ T₂, HasDerivAt d (W (d t)) t)
    (h : c t₀ = d t₀) : EqOn c d (Ioo T₁ T₂) :=
  ODE_solution_unique_of_mem_Ioo (v := fun _ => W) (s := fun _ => univ) (K := L)
    (fun _ _ => hW.lipschitzOnWith) h0 (fun t ht => ⟨hc t ht, mem_univ _⟩) (fun t ht => ⟨hd t ht, mem_univ _⟩) h

/-- Two global solutions that agree at one time are equal. -/
theorem solution_unique (hW : LipschitzWith L W) {c d : ℝ → F} {t₀ : ℝ} (hc : ∀ t, HasDerivAt c (W (c t)) t)
    (hd : ∀ t, HasDerivAt d (W (d t)) t) (h : c t₀ = d t₀) : c = d :=
  ODE_solution_unique_univ (v := fun _ => W) (s := fun _ => univ) (K := L)
    (fun _ => hW.lipschitzOnWith) (fun t => ⟨hc t, mem_univ _⟩) (fun t => ⟨hd t, mem_univ _⟩) h

/-- A solution on a bounded interval. -/
theorem exists_solution_Ioo [CompleteSpace F] (hW : LipschitzWith L W) {M : ℝ≥0} (hM : ∀ x, ‖W x‖ ≤ M) (a : F)
    {T : ℝ} (hT : 0 < T) : ∃ c : ℝ → F, c 0 = a ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt c (W (c t)) t := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hP : IsPicardLindelof (fun _ => W) (⟨0, h0⟩ : Icc (-T) T) a (M * T.toNNReal) 0 M L := by
    refine ⟨fun _ _ => hW.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => hM x, ?_⟩
    simp [Real.coe_toNNReal T hT.le]
  obtain ⟨c, hc0, hc⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨c, hc0, fun t ht => (hc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- A bounded Lipschitz field has a global solution through every point. -/
theorem exists_solution [CompleteSpace F] (hW : LipschitzWith L W) {M : ℝ≥0} (hM : ∀ x, ‖W x‖ ≤ M) (a : F) :
    ∃ c : ℝ → F, c 0 = a ∧ ∀ t, HasDerivAt c (W (c t)) t := by
  choose! g hg0 hg using fun (T : ℝ) (hT : 0 < T) => exists_solution_Ioo hW hM a hT
  have key : ∀ S T : ℝ, 0 < S → S ≤ T → EqOn (g S) (g T) (Ioo (-S) S) := fun S T hS hST =>
    eqOn_Ioo hW ⟨by linarith, hS⟩ (hg S hS)
      (fun t ht => hg T (hS.trans_le hST) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ((hg0 S hS).trans (hg0 T (hS.trans_le hST)).symm)
  refine ⟨fun t => g (|t| + 1) t, by simpa using hg0 1 one_pos, fun t => ?_⟩
  have hpos : ∀ r : ℝ, 0 < |r| + 1 := fun r => by positivity
  have mem : ∀ r : ℝ, r ∈ Ioo (-(|r| + 1)) (|r| + 1) := fun r =>
    ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
  have h2 : (0 : ℝ) < |t| + 2 := by positivity
  have ev : (fun r => g (|r| + 1) r) =ᶠ[𝓝 t] g (|t| + 2) := by
    have : ∀ᶠ r : ℝ in 𝓝 t, |r| < |t| + 1 := (continuous_abs.tendsto t).eventually_lt_const (by linarith)
    filter_upwards [this] with r hr
    exact key _ _ (hpos r) (by linarith) (mem r)
  have h3 : g (|t| + 1) t = g (|t| + 2) t := ev.eq_of_nhds
  simp only [h3]
  exact (hg _ h2 t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).congr_of_eventuallyEq ev

/-- A bounded Lipschitz field on a Banach space has a global flow. -/
theorem exists_isFlow [CompleteSpace F] (hW : LipschitzWith L W) {M : ℝ≥0} (hM : ∀ x, ‖W x‖ ≤ M) :
    ∃ φ, IsFlow W φ := by
  choose c h0 hc using exists_solution hW hM
  exact ⟨fun t a => c a t, h0, hc⟩

namespace IsFlow

theorem add (h : IsFlow W φ) (hW : LipschitzWith L W) (s t : ℝ) (a : F) : φ (s + t) a = φ s (φ t a) := by
  have h1 : (fun r => φ (r + t) a) = fun r => φ r (φ t a) :=
    solution_unique hW (t₀ := 0) (fun r => (h.deriv a (r + t)).comp_add_const r t) (h.deriv (φ t a))
      (by simp [h.zero])
  exact congrFun h1 s

/-- The curve `s ↦ φ (s t) a` on `[0, 1]`. -/
theorem hasDerivAt_mul (h : IsFlow W φ) (a : F) (t s : ℝ) :
    HasDerivAt (fun r => φ (r * t) a) (t • W (φ (s * t) a)) s := by
  have h1 : HasDerivAt (fun r : ℝ => r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
  exact (h.deriv a (s * t)).scomp s h1

theorem lipschitzWith_mul (hW : LipschitzWith L W) (t : ℝ) : LipschitzWith (‖t‖₊ * L) (fun x => t • W x) :=
  (_root_.lipschitzWith_smul t).comp hW

/-- The flow at the time `t` changes distances by the factor `exp (L |t|)` at most. -/
theorem dist_le (h : IsFlow W φ) (hW : LipschitzWith L W) (t : ℝ) (a b : F) :
    dist (φ t a) (φ t b) ≤ dist a b * Real.exp (L * |t|) := by
  have h1 := dist_le_of_trajectories_ODE (v := fun _ x => t • W x) (K := ‖t‖₊ * L) (a := 0) (b := 1)
    (f := fun r => φ (r * t) a) (g := fun r => φ (r * t) b) (δ := dist a b)
    (fun _ => lipschitzWith_mul hW t)
    (fun s _ => (h.hasDerivAt_mul a t s).continuousAt.continuousWithinAt)
    (fun s _ => (h.hasDerivAt_mul a t s).hasDerivWithinAt)
    (fun s _ => (h.hasDerivAt_mul b t s).continuousAt.continuousWithinAt)
    (fun s _ => (h.hasDerivAt_mul b t s).hasDerivWithinAt) (by simp [h.zero]) 1 ⟨zero_le_one, le_rfl⟩
  simpa [mul_comm] using h1

theorem continuous (h : IsFlow W φ) (hW : LipschitzWith L W) : Continuous fun q : ℝ × F => φ q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, a⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : ContinuousAt (fun q : ℝ × F => dist q.2 a * Real.exp (L * |q.1|) + dist (φ q.1 a) (φ t a)) (t, a) := by
    have : ContinuousAt (fun q : ℝ × F => φ q.1 a) (t, a) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun r => φ r a) (h.deriv a t).continuousAt continuousAt_fst
    have he : Continuous fun q : ℝ × F => Real.exp (L * |q.1|) := by fun_prop
    exact ((continuousAt_snd.dist continuousAt_const).mul he.continuousAt).add (this.dist continuousAt_const)
  have h2 := h1.tendsto
  simp only [dist_self, zero_mul, add_zero] at h2
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h2
  exact (dist_triangle _ (φ q.1 a) _).trans (add_le_add_left (h.dist_le hW q.1 q.2 a) _)

/-- The speed bound. -/
theorem dist_self_le (h : IsFlow W φ) {M : ℝ≥0} (hM : ∀ x, ‖W x‖ ≤ M) (t : ℝ) (a : F) : ‖φ t a - a‖ ≤ M * |t| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => φ r a) (s := univ) (C := M) (x := 0)
    (y := t) (fun r _ => (h.deriv a r).hasDerivWithinAt) (fun r _ => hM _) convex_univ (mem_univ _) (mem_univ _)
  simpa [h.zero] using h1

end IsFlow

end Global

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → E} {L : ℝ≥0} {φ : ℝ → E → E}

/-- The solution of the linearized equation for small times, continuous in the time and the starting point. It is a
component of the flow of an extended field. -/
theorem exists_linearization [FiniteDimensional ℝ E] (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B)
    (h : IsFlow B φ) : ∃ ε > 0, ∃ V : ℝ → E → E →L[ℝ] E, Continuous (fun q : ℝ × E => V q.1 q.2) ∧
      (∀ a, V 0 a = ContinuousLinearMap.id ℝ E) ∧
      ∀ a, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun r => V r a) ((fderiv ℝ B (φ t a)).comp (V t a)) t := by
  have := FiniteDimensional.complete ℝ E
  let ψ : ContDiffBump (ContinuousLinearMap.id ℝ E) := ⟨1, 2, one_pos, one_lt_two⟩
  let W : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun q => ψ q.2 • (B q.1, (fderiv ℝ B q.1).comp q.2)
  have hA : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  have hW : ContDiff ℝ ∞ W :=
    (ψ.contDiff.comp contDiff_snd).smul
      ((hB.comp contDiff_fst).prodMk ((hA.comp contDiff_fst).clm_comp contDiff_snd))
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro (K := tsupport B ×ˢ tsupport ψ)
      (IsCompact.prod hc ψ.hasCompactSupport) fun q hq => ?_
    rcases not_and_or.1 (fun hh => hq (mk_mem_prod hh.1 hh.2)) with h1 | h1
    · simp [W, image_eq_zero_of_notMem_tsupport h1, fderiv_of_notMem_tsupport (𝕜 := ℝ) h1]
    · simp [W, image_eq_zero_of_notMem_tsupport h1]
  obtain ⟨LW, hLW⟩ := hW.lipschitzWith_of_hasCompactSupport hWc (by simp)
  obtain ⟨L, hL⟩ := hB.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨M, hM⟩ := hWc.exists_bound_of_continuous hW.continuous
  obtain ⟨Ψ, hΨ⟩ := exists_isFlow hLW (M := M.toNNReal) fun x => (hM x).trans (Real.le_coe_toNNReal M)
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ t q, ‖Ψ t q - q‖ ≤ N * |t| :=
    ⟨_, NNReal.coe_nonneg M.toNNReal, hΨ.dist_self_le fun x => (hM x).trans (Real.le_coe_toNNReal M)⟩
  have hε : 0 < 1 / (N + 1) := by positivity
  have hsmall : ∀ a, ∀ t ∈ Ioo (-(1 / (N + 1))) (1 / (N + 1)), ψ (Ψ t (a, ContinuousLinearMap.id ℝ E)).2 = 1 := by
    intro a t ht
    refine ψ.one_of_mem_closedBall ?_
    have h1 : ‖Ψ t (a, ContinuousLinearMap.id ℝ E) - (a, ContinuousLinearMap.id ℝ E)‖ ≤ 1 := by
      refine (hN t _).trans ?_
      calc N * |t| ≤ N * (1 / (N + 1)) := by gcongr; exact (abs_lt.2 ht).le
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    rw [mem_closedBall_iff_norm]
    exact (norm_snd_le (Ψ t (a, ContinuousLinearMap.id ℝ E) - (a, ContinuousLinearMap.id ℝ E))).trans h1
  have hd : ∀ a, ∀ t ∈ Ioo (-(1 / (N + 1))) (1 / (N + 1)), HasDerivAt (fun r => Ψ r (a, ContinuousLinearMap.id ℝ E))
      (B (Ψ t (a, ContinuousLinearMap.id ℝ E)).1, (fderiv ℝ B (Ψ t (a, ContinuousLinearMap.id ℝ E)).1).comp
        (Ψ t (a, ContinuousLinearMap.id ℝ E)).2) t := by
    intro a t ht
    have h1 := hΨ.deriv (a, ContinuousLinearMap.id ℝ E) t
    simpa only [W, hsmall a t ht, one_smul] using h1
  have hfst : ∀ a, ∀ t ∈ Ioo (-(1 / (N + 1))) (1 / (N + 1)), (Ψ t (a, ContinuousLinearMap.id ℝ E)).1 = φ t a := by
    intro a
    refine eqOn_Ioo hL (t₀ := 0) ⟨by linarith, hε⟩ (fun t ht => ?_) (fun t _ => h.deriv a t) (by
      rw [hΨ.zero, h.zero])
    exact (hd a t ht).fst
  refine ⟨1 / (N + 1), hε, fun t a => (Ψ t (a, ContinuousLinearMap.id ℝ E)).2, ?_, fun a => ?_, fun a t ht => ?_⟩
  · exact continuous_snd.comp ((hΨ.continuous hLW).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  · simp [hΨ.zero]
  · rw [← hfst a t ht]
    exact (hd a t ht).snd

/-- The second-order remainder of a field whose derivative is Lipschitz. -/
theorem norm_remainder_le (hB : Differentiable ℝ B) {C : ℝ≥0} (hC : LipschitzWith C (fderiv ℝ B)) (x y : E) :
    ‖B y - B x - fderiv ℝ B x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := B) (φ := fderiv ℝ B x) (C := C * ‖y - x‖)
    (s := segment ℝ x y) (x := x) (y := y) (fun z _ => hB z) (fun z hz => ?_) (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · rwa [mul_assoc, ← sq] at h1
  · refine (hC.norm_sub_le z x).trans ?_
    gcongr
    exact norm_sub_le_of_mem_segment hz

theorem gronwallBound_mul (K ε c x : ℝ) : gronwallBound 0 K (ε * c) x = gronwallBound 0 K ε x * c := by
  by_cases hK : K = 0
  · subst hK; simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

/-- The error of the linearization along a trajectory, with the time scaled to `[0, 1]`. -/
theorem hasDerivAt_error (h : IsFlow B φ) {V : ℝ → E →L[ℝ] E} {a x v : E} {s t : ℝ}
    (hV : HasDerivAt V ((fderiv ℝ B (φ (s * t) a)).comp (V (s * t))) (s * t)) :
    HasDerivAt (fun r => φ (r * t) x - φ (r * t) a - V (r * t) v)
      (t • (B (φ (s * t) x) - B (φ (s * t) a) - fderiv ℝ B (φ (s * t) a) (V (s * t) v))) s := by
  have h1 : HasDerivAt (fun r : ℝ => r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
  have h2 : HasDerivAt (fun r => V r v) (fderiv ℝ B (φ (s * t) a) (V (s * t) v)) (s * t) := by
    simpa using hV.clm_apply (hasDerivAt_const (s * t) v)
  have h3 : HasDerivAt (fun r => V (r * t) v) (t • fderiv ℝ B (φ (s * t) a) (V (s * t) v)) s :=
    HasDerivAt.scomp (h := fun r : ℝ => r * t) s h2 h1
  exact (((h.hasDerivAt_mul x t s).sub (h.hasDerivAt_mul a t s)).sub h3).congr_deriv (by rw [smul_sub, smul_sub])

/-- The solution of the linearized equation is the derivative of the flow with respect to the starting point. -/
theorem hasFDerivAt_of_linearization (hB : Differentiable ℝ B) (hL : LipschitzWith L B) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ B)) (h : IsFlow B φ) {ε : ℝ} {V : ℝ → E → E →L[ℝ] E}
    (hV0 : ∀ a, V 0 a = ContinuousLinearMap.id ℝ E)
    (hV : ∀ a, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun r => V r a) ((fderiv ℝ B (φ t a)).comp (V t a)) t)
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) (a : E) : HasFDerivAt (φ t) (V t a) a := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * t ∈ Ioo (-ε) ε := fun s hs => by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt (abs_lt.2 ht)
  have key : ∀ x, ‖φ t x - φ t a - V t a (x - a)‖ ≤
      gronwallBound 0 (|t| * L) (|t| * (C * Real.exp (L * |t|) ^ 2)) 1 * ‖x - a‖ ^ 2 := by
    intro x
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => φ (r * t) x - φ (r * t) a - V (r * t) a (x - a))
        (t • (B (φ (s * t) x) - B (φ (s * t) a) - fderiv ℝ B (φ (s * t) a) (V (s * t) a (x - a)))) s :=
      fun s hs => hasDerivAt_error h (hV a _ (hmem s hs))
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1) (δ := 0) (K := |t| * L)
      (ε := |t| * (C * Real.exp (L * |t|) ^ 2) * ‖x - a‖ ^ 2)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [h.zero, hV0]) ?_ 1
      ⟨zero_le_one, le_rfl⟩
    · simpa [gronwallBound_mul] using h1
    · intro s hs
      have hu : ‖φ (s * t) x - φ (s * t) a‖ ≤ ‖x - a‖ * Real.exp (L * |t|) := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        have h5 : |s * t| ≤ |t| := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (abs_nonneg t) hs.2.le
        exact (h.dist_le hL _ _ _).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 L.2)) dist_nonneg)
      have hr := norm_remainder_le hB hC (φ (s * t) a) (φ (s * t) x)
      have hA : ‖fderiv ℝ B (φ (s * t) a)‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
      set A := fderiv ℝ B (φ (s * t) a)
      set u := φ (s * t) x - φ (s * t) a
      set v := V (s * t) a (x - a)
      rw [norm_smul, Real.norm_eq_abs]
      have e1 : B (φ (s * t) x) - B (φ (s * t) a) - A v = (B (φ (s * t) x) - B (φ (s * t) a) - A u) + A (u - v) := by
        have h6 : A (u - v) = A u - A v := map_sub A u v
        rw [h6]; abel
      calc |t| * ‖B (φ (s * t) x) - B (φ (s * t) a) - A v‖
          ≤ |t| * (C * (‖x - a‖ * Real.exp (L * |t|)) ^ 2 + L * ‖u - v‖) := by
            rw [e1]
            gcongr
            refine (norm_add_le _ _).trans (add_le_add (hr.trans (by gcongr)) ?_)
            exact (A.le_opNorm _).trans (by gcongr)
        _ = |t| * L * ‖u - v‖ + |t| * (C * Real.exp (L * |t|) ^ 2) * ‖x - a‖ ^ 2 := by ring
  have h1 : HasFDerivAt (fun x => φ t x - φ t a - V t a (x - a)) (0 : E →L[ℝ] E) a := by
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound
      (gronwallBound 0 (|t| * L) (|t| * (C * Real.exp (L * |t|) ^ 2)) 1) (Filter.Eventually.of_forall
      fun x => ?_)) one_lt_two
    rw [norm_pow, norm_norm]
    exact key x
  have h2 : HasFDerivAt (fun x => V t a x - V t a a) (V t a) a := (V t a).hasFDerivAt.sub_const _
  have h3 := (h1.add h2).add_const (φ t a)
  rw [zero_add] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, map_sub]
  abel

/-- The flow of a smooth field with compact support is of class `C¹` in the time and the starting point together, and
its derivative with respect to the starting point solves the linearized equation. -/
theorem contDiff_flow [FiniteDimensional ℝ E] (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B) (h : IsFlow B φ) :
    ContDiff ℝ 1 (fun q : ℝ × E => φ q.1 q.2) ∧
      ∀ a t, ∃ V : ℝ → E →L[ℝ] E, V 0 = ContinuousLinearMap.id ℝ E ∧ HasDerivAt V (fderiv ℝ B (φ t a)) 0 ∧
        ∀ᶠ s in 𝓝 0, fderiv ℝ (φ (s + t)) a = (V s).comp (fderiv ℝ (φ t) a) := by
  obtain ⟨ε, hε, V, hVc, hV0, hV⟩ := exists_linearization hB hc h
  obtain ⟨L, hL⟩ := hB.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨C, hC⟩ := (hB.fderiv_right (m := ∞) (by simp)).lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
  have hBd : Differentiable ℝ B := hB.differentiable (by simp)
  have hd : ∀ t ∈ Ioo (-ε) ε, ∀ a, HasFDerivAt (φ t) (V t a) a := fun t ht a =>
    hasFDerivAt_of_linearization hBd hL hC h hV0 hV ht a
  have hφ := h.continuous hL
  have small : ∀ t ∈ Ioo (-ε) ε, ∀ a, ContDiffAt ℝ 1 (fun q : ℝ × E => φ q.1 q.2) (t, a) := by
    intro t ht a
    rw [contDiffAt_one_iff]
    refine ⟨fun q => (ContinuousLinearMap.toSpanSingleton ℝ (B (φ q.1 q.2))).coprod (V q.1 q.2),
      Ioo (-ε) ε ×ˢ univ, prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) Filter.univ_mem, ?_, ?_⟩
    · refine Continuous.continuousOn ?_
      have h1 : Continuous fun q : ℝ × E => ContinuousLinearMap.toSpanSingleton ℝ (B (φ q.1 q.2)) :=
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp (hB.continuous.comp hφ)
      exact h1.continuousLinearMapCoprod hVc
    · rintro ⟨s, b⟩ ⟨hs, -⟩
      refine (hasStrictFDerivAt_uncurry_coprod (u := (s, b)) (f := φ)
        (f₁ := fun s b => ContinuousLinearMap.toSpanSingleton ℝ (B (φ s b))) (f₂ := V) ?_ ?_ ?_ ?_).hasFDerivAt
      · exact Filter.Eventually.of_forall fun v => (h.deriv v.2 v.1).hasFDerivAt
      · filter_upwards [prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (Filter.univ_mem (f := 𝓝 b))] with v hv
        exact hd v.1 hv.1 v.2
      · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp
          (hB.continuous.comp hφ)).continuousAt
      · exact hVc.continuousAt
  have small' : ∀ t ∈ Ioo (-ε) ε, ContDiff ℝ 1 (φ t) := fun t ht => contDiff_iff_contDiffAt.2 fun a =>
    (small t ht a).comp a (contDiffAt_const.prodMk contDiffAt_id)
  have iter : ∀ (n : ℕ), ∀ t ∈ Ioo (-ε) ε, ContDiff ℝ 1 (φ (n * t)) := by
    intro n t ht
    induction n with
    | zero =>
      have : φ ((0 : ℕ) * t) = id := by ext a; simp [h.zero]
      rw [this]; exact contDiff_id
    | succ n ih =>
      have : φ ((n + 1 : ℕ) * t) = φ (n * t) ∘ φ t := by
        ext a
        rw [Function.comp_apply, ← h.add hL]
        congr 1; push_cast; ring
      rw [this]; exact ih.comp (small' t ht)
  have all : ∀ t, ContDiff ℝ 1 (φ t) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hn0 : (0 : ℝ) < n := (by positivity : 0 ≤ |t| / ε).trans_lt hn
    have h1 := iter n (t / n) (abs_lt.1 (by
      rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
      rwa [div_lt_iff₀ hε, mul_comm] at hn))
    rwa [mul_div_cancel₀ _ hn0.ne'] at h1
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun ⟨t, a⟩ => ?_, fun a t => ⟨fun s => V s (φ t a), hV0 _, ?_, ?_⟩⟩
  · have h1 : (fun q : ℝ × E => φ q.1 q.2) = (fun q : ℝ × E => φ q.1 q.2) ∘ fun q : ℝ × E => (q.1 - t, φ t q.2) := by
      ext q
      simp only [Function.comp_apply]
      rw [← h.add hL, sub_add_cancel]
    rw [h1]
    refine ContDiffAt.comp (t, a) ?_
      ((contDiffAt_fst.sub contDiffAt_const).prodMk ((all t).contDiffAt.comp (t, a) contDiffAt_snd))
    simpa using small 0 h0 (φ t a)
  · have h1 := hV (φ t a) 0 h0
    rwa [hV0, h.zero, ContinuousLinearMap.comp_id] at h1
  · filter_upwards [Ioo_mem_nhds h0.1 h0.2] with s hs
    have h1 : φ (s + t) = φ s ∘ φ t := by ext b; rw [Function.comp_apply, h.add hL]
    rw [h1]
    exact ((hd s hs (φ t a)).comp a ((all t).differentiable one_ne_zero a).hasFDerivAt).fderiv

end Smooth

section Determinant

/-- The determinant of a linear map of the space in coordinates. -/
theorem det_eq (A : Space →L[ℝ] Space) : A.det =
    (Matrix.of fun i j : Fin 3 => A (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

theorem trace_eq (A : Space →L[ℝ] Space) : LinearMap.trace ℝ Space A =
    ∑ i : Fin 3, A (EuclideanSpace.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.trace]
  simp [LinearMap.toMatrix_apply]

/-- The derivative of the determinant at the identity is the trace. -/
theorem hasDerivAt_det {V : ℝ → Space →L[ℝ] Space} {A : Space →L[ℝ] Space}
    (h0 : V 0 = ContinuousLinearMap.id ℝ Space) (hV : HasDerivAt V A 0) :
    HasDerivAt (fun s => (V s).det) (LinearMap.trace ℝ Space A) 0 := by
  have hm : ∀ i j : Fin 3, HasDerivAt (fun s => V s (EuclideanSpace.single j 1) i)
      (A (EuclideanSpace.single j 1) i) 0 := by
    intro i j
    have h1 : HasDerivAt (fun s => V s (EuclideanSpace.single j 1)) (A (EuclideanSpace.single j 1)) 0 := by
      simpa using hV.clm_apply (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single j (1 : ℝ)))
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  simp only [det_eq, Matrix.det_fin_three, Matrix.of_apply]
  refine ((((((((hm 0 0).mul (hm 1 1)).mul (hm 2 2)).sub (((hm 0 0).mul (hm 1 2)).mul (hm 2 1))).sub
    (((hm 0 1).mul (hm 1 0)).mul (hm 2 2))).add (((hm 0 1).mul (hm 1 2)).mul (hm 2 0))).add
    (((hm 0 2).mul (hm 1 0)).mul (hm 2 1))).sub (((hm 0 2).mul (hm 1 1)).mul (hm 2 0))).congr_deriv ?_
  rw [trace_eq, Fin.sum_univ_three]
  simp [h0]

/-- The equation of Liouville for the Jacobian determinant of the flow. -/
theorem hasDerivAt_det_flow {B : Space → Space} {φ : ℝ → Space → Space} (hB : ContDiff ℝ ∞ B)
    (hc : HasCompactSupport B) (h : IsFlow B φ) (a : Space) (t : ℝ) :
    HasDerivAt (fun r => (fderiv ℝ (φ r) a).det)
      (LinearMap.trace ℝ Space (fderiv ℝ B (φ t a)) * (fderiv ℝ (φ t) a).det) t := by
  obtain ⟨V, h0, hV, hev⟩ := (contDiff_flow hB hc h).2 a t
  have h1 : HasDerivAt (fun s => (fderiv ℝ (φ (s + t)) a).det)
      (LinearMap.trace ℝ Space (fderiv ℝ B (φ t a)) * (fderiv ℝ (φ t) a).det) 0 := by
    refine ((hasDerivAt_det h0 hV).mul_const _).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    rw [hs, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have h2 : HasDerivAt (fun r => (fderiv ℝ (φ (r - t + t)) a).det) _ t :=
    HasDerivAt.comp_sub_const (f := fun s => (fderiv ℝ (φ (s + t)) a).det) t t (by rwa [sub_self])
  simpa using h2

end Determinant

/-- A field that is smooth near a compact set agrees near this set with a smooth field with compact support. -/
theorem exists_cutoff {B : Space → Space} {K : Set Space} (hK : IsCompact K) (hB : SmoothUpTo K B) :
    ∃ (B' : Space → Space) (O : Set Space), IsOpen O ∧ K ⊆ O ∧ (∀ a ∈ O, B' a = B a) ∧ ContDiff ℝ ∞ B' ∧
      HasCompactSupport B' := by
  obtain ⟨U, hU, hKU, hBU⟩ := hB
  obtain ⟨K₁, hK₁, h1, h1U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, h2, h2U⟩ := exists_compact_between hK₁ hU h1U
  obtain ⟨b, hb, -, hb0, hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK₁.isClosed h2
  have h0 : ∀ a ∉ K₂, b a = 0 := fun a ha => by
    by_contra h
    exact ha (interior_subset (hb0 ▸ Function.mem_support.2 h))
  refine ⟨fun a => b a • B a, interior K₁, isOpen_interior, h1, fun a ha => ?_, ?_, ?_⟩
  · simp only [(hb1 a).1 (interior_subset ha), one_smul]
  · refine contDiff_iff_contDiffAt.2 fun a => ?_
    by_cases ha : a ∈ U
    · exact hb.contDiffAt.smul (hBU.contDiffAt (hU.mem_nhds ha))
    · have : (fun a => b a • B a) =ᶠ[𝓝 a] fun _ => 0 := by
        filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun h => ha (h2U h)] with x hx
        rw [h0 x hx, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · exact HasCompactSupport.intro hK₂ fun a ha => by rw [h0 a ha, zero_smul]

end FieldFlow

/-- A field that is smooth near a compact set `K` agrees near `K` with a field `B'` that has a global flow `φ` of class
`C¹`. As long as a trajectory stays in the neighbourhood and the divergence vanishes along it, the flow preserves
the volume. -/
theorem exists_flow {B : Space → Space} {K : Set Space} (hK : IsCompact K) (hB : SmoothUpTo K B) :
    ∃ (φ : ℝ → Space → Space) (B' : Space → Space) (O : Set Space), IsOpen O ∧ K ⊆ O ∧ (∀ a ∈ O, B' a = B a) ∧
      ContDiff ℝ 1 B' ∧ (∃ L, LipschitzWith L B') ∧ ContDiff ℝ 1 (fun q : ℝ × Space => φ q.1 q.2) ∧
      (∀ a, φ 0 a = a) ∧ (∀ s t a, φ (s + t) a = φ s (φ t a)) ∧
      (∀ a t, HasDerivAt (fun r => φ r a) (B' (φ t a)) t) ∧
      ∀ a t, (∀ s ∈ uIcc 0 t, φ s a ∈ O ∧ LinearMap.trace ℝ Space (fderiv ℝ B (φ s a)) = 0) →
        (fderiv ℝ (φ t) a).det = 1 := by
  obtain ⟨B', O, hO, hKO, hBO, hB', hc⟩ := FieldFlow.exists_cutoff hK hB
  obtain ⟨L, hL⟩ := hB'.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hB'.continuous
  obtain ⟨φ, hφ⟩ := FieldFlow.exists_isFlow hL (M := M.toNNReal) fun x => (hM x).trans (Real.le_coe_toNNReal M)
  refine ⟨φ, B', O, hO, hKO, hBO, hB'.of_le (by simp), ⟨L, hL⟩, (FieldFlow.contDiff_flow hB' hc hφ).1, hφ.zero,
    hφ.add hL, hφ.deriv, fun a t ht => ?_⟩
  have hd := FieldFlow.hasDerivAt_det_flow hB' hc hφ a
  have h0 : ∀ s ∈ uIcc 0 t, HasDerivWithinAt (fun r => (fderiv ℝ (φ r) a).det) 0 (uIcc 0 t) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := ht s hs
    have h3 : fderiv ℝ B' (φ s a) = fderiv ℝ B (φ s a) :=
      Filter.EventuallyEq.fderiv_eq (by filter_upwards [hO.mem_nhds h1] with x hx using hBO x hx)
    have h4 := hd s
    rw [h3, h2, zero_mul] at h4
    exact h4.hasDerivWithinAt
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h0 (fun _ _ => by simp) (convex_uIcc 0 t)
    left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  have h2 : φ 0 = id := by ext b; simp [hφ.zero]
  rw [h1, h2, fderiv_id]
  simp [ContinuousLinearMap.det]

end PlasmaEnergy
