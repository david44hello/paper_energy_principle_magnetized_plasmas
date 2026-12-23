-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FieldLines

public section

/-!
# Theorem 2: the energy change as a sum over field lines
-/

open scoped ContDiff ENNReal
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma}

namespace TheoremTwo

/-- A solution of `γ' = W(γ)` with a smooth field `W` is smooth. -/
theorem contDiff_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → E} {γ : ℝ → E}
    (hW : ContDiff ℝ ∞ W) (hγ : ∀ t, HasDerivAt γ (W (γ t)) t) : ContDiff ℝ ∞ γ := by
  have h1 : deriv γ = fun t => W (γ t) := funext fun t => (hγ t).deriv
  have h2 : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 h2.continuous
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2 ⟨h2, fun h => absurd h (by simp), ?_⟩
    rw [h1]
    exact (hW.of_le (by exact_mod_cast le_top)).comp ih

theorem continuousOn_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) : ContinuousOn c (Icc 0 T) := fun t ht =>
  (hc.hasDerivWithinAt t ht).continuousWithinAt

theorem isCompact_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) : IsCompact (c '' Icc 0 T) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_line hc)

theorem line_subset {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) : c '' Icc 0 T ⊆ P.region.carrier := by
  rintro _ ⟨t, ht, rfl⟩
  exact hc.mem t ht

theorem smoothUpTo_mono {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D K : Set E} {f : E → F} (h : SmoothUpTo D f) (hK : K ⊆ D) :
    SmoothUpTo K f := by
  obtain ⟨U, hU, hDU, hf⟩ := h
  exact ⟨U, hU, hK.trans hDU, hf⟩

/-- A field line is the restriction of a curve that is smooth for all times. -/
theorem exists_smooth_line (hB : SmoothUpTo P.region.carrier P.field) {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    ∃ γ : ℝ → Space, ContDiff ℝ ∞ γ ∧ EqOn c γ (Icc 0 T) := by
  obtain ⟨B', O, -, hKO, hBO, hB', hs⟩ := FieldFlow.exists_cutoff (isCompact_line hc)
    (smoothUpTo_mono hB (line_subset hc))
  obtain ⟨L, hL⟩ := hB'.lipschitzWith_of_hasCompactSupport hs (by simp)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hB'.continuous
  obtain ⟨γ, h0, hγ⟩ := FieldFlow.exists_solution hL (M := M.toNNReal)
    (fun x => (hM x).trans (Real.le_coe_toNNReal M)) (c 0)
  refine ⟨γ, contDiff_of_hasDerivAt hB' hγ, ?_⟩
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => B') (s := fun _ => univ) (K := L)
    (fun _ _ => hL.lipschitzOnWith) (continuousOn_line hc) (fun t ht => ?_) (fun _ _ => mem_univ _)
    (fun t _ => (hγ t).continuousAt.continuousWithinAt) (fun t _ => (hγ t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) h0.symm
  have h1 := hc.hasDerivWithinAt t (Ico_subset_Icc_self ht)
  rw [← hBO _ (hKO ⟨t, Ico_subset_Icc_self ht, rfl⟩)] at h1
  exact h1.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- A smooth function on the line, restricted to `[0, T]`, is piecewise smooth. -/
theorem piecewiseSmooth_of_eqOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f g : ℝ → F}
    (hg : ContDiff ℝ ∞ g) (h : EqOn f g (Icc 0 T)) : PiecewiseSmooth T f := by
  refine ⟨fun t ht => ⟨g, hg, ?_⟩, fun t ht => ⟨g, hg, ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr using h ⟨ht.1.trans hr.1.le, hr.2.le⟩
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr using h ⟨hr.1.le, hr.2.le.trans ht.2⟩

/-- A map that is smooth up to the walls and its Jacobian determinant are piecewise smooth along a field line. -/
theorem piecewiseSmooth_map (hB : SmoothUpTo P.region.carrier P.field) {X : Space → Space}
    (hX : SmoothUpTo P.region.carrier X) {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    PiecewiseSmooth T (fun t => X (c t)) ∧ PiecewiseSmooth T fun t => (fderiv ℝ X (c t)).det := by
  obtain ⟨γ, hγ, hcγ⟩ := exists_smooth_line hB hc
  obtain ⟨X', O, hO, hKO, hXO, hX', -⟩ := FieldFlow.exists_cutoff (isCompact_line hc)
    (smoothUpTo_mono hX (line_subset hc))
  have hmem : ∀ t ∈ Icc 0 T, c t ∈ O := fun t ht => hKO ⟨t, ht, rfl⟩
  refine ⟨piecewiseSmooth_of_eqOn (g := fun t => X' (γ t)) (hX'.comp hγ) fun t ht => ?_,
    piecewiseSmooth_of_eqOn (g := fun t => (fderiv ℝ X' (γ t)).det) ?_ fun t ht => ?_⟩
  · simp only [← hcγ ht, hXO _ (hmem t ht)]
  · have h1 : ContDiff ℝ ∞ fun t => fderiv ℝ X' (γ t) := (hX'.fderiv_right (m := ∞) (by simp)).comp hγ
    have h2 : ∀ (v : Space) (i : Fin 3), ContDiff ℝ ∞ fun t => fderiv ℝ X' (γ t) v i := fun v i =>
      contDiff_euclidean.1 (h1.clm_apply contDiff_const) i
    simp only [FieldFlow.det_eq, Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  · have h1 : X' =ᶠ[nhds (c t)] X := Filter.eventuallyEq_of_mem (hO.mem_nhds (hmem t ht)) hXO
    simp only [← hcγ ht, h1.fderiv_eq]

/-- The derivative of `X ∘ c` at an inner point of the line. -/
theorem deriv_map {X : Space → Space} (hX : SmoothUpTo P.region.carrier X) {c : ℝ → Space} {T : ℝ}
    (hc : P.IsLine c T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun t => X (c t)) t = fderiv ℝ X (c t) (P.field (c t)) := by
  have ht' := Ioo_subset_Icc_self ht
  exact ((hX.differentiableAt (hc.mem t ht')).hasFDerivAt.comp_hasDerivAt t
    ((hc.hasDerivWithinAt t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2))).deriv

end TheoremTwo

open TheoremTwo

/-- An admissible map gives an admitted curve and an admitted function `J` for every field line. -/
theorem isCompetitor_of_isAdmissible (hP : P.IsBalanced) {X : Space → Space} (hX : P.region.IsAdmissible X)
    {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    P.IsCompetitor c T (fun t => X (c t)) fun t => (fderiv ℝ X (c t)).det := by
  obtain ⟨hX1, Y, hY, hYX⟩ := hX
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hc.pos.le⟩
  obtain ⟨hs, hJ⟩ := piecewiseSmooth_map hP.smooth_field hX1.smooth hc
  refine ⟨⟨fun r t => Y r (c t), ?_, fun r hr t ht => (hY.isPlasmaMap r hr).bijOn.mapsTo (hc.mem t ht),
    fun t ht => ⟨hY.start _ (hc.mem t ht), hYX _ (hc.mem t ht)⟩, fun r hr => ⟨?_, (hY.isPlasmaMap r hr).held _⟩⟩,
    hs, hJ, ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × ℝ => (q.1, c q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      continuousOn_fst.prodMk ((continuousOn_line hc).comp continuousOn_snd fun q hq => hq.2)
    exact hY.smooth.continuousOn.comp h1 fun q hq => ⟨hq.1, hc.mem _ hq.2⟩
  · have hm := hY.isPlasmaMap r hr
    change Y r (c T) - Y r (c 0) = c T - c 0
    rcases hc.ends with ⟨h1, h2⟩ | ⟨-, h2, -⟩
    · rw [hm.held _ h1, hm.held _ h2]
    · have h3 := hm.periodic _ (hc.mem 0 h0) _ h2
      rw [add_sub_cancel] at h3
      rw [h3, add_sub_cancel_left]
  · have h1 : ContinuousOn (fun t => (fderiv ℝ X (c t)).det) (Icc 0 T) :=
      hX1.continuousOn_det.comp (continuousOn_line hc) hc.mem
    obtain ⟨t₁, ht₁, h2⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ h1
    obtain ⟨t₂, -, h3⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ h1
    exact ⟨_, hX1.det_pos _ (hc.mem _ ht₁), _, fun t ht => ⟨h2 ht, h3 ht⟩⟩

/-- The energy of a field line under an admissible map is the integral of `w` along the line. -/
theorem lineEnergy_of_isAdmissible (hP : P.IsBalanced) {X : Space → Space} (hX : P.region.IsAdmissible X)
    {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    P.lineEnergy c T (fun t => X (c t)) (fun t => (fderiv ℝ X (c t)).det) =
      ∫ t in (0 : ℝ)..T, P.w (c t) (X (c t)) (fderiv ℝ X (c t) (P.field (c t))) (fderiv ℝ X (c t)).det := by
  refine intervalIntegral.integral_congr_Ioo_of_le hc.pos.le fun t ht => ?_
  simp only [deriv_map hX.1.smooth hc ht]

/-- **Theorem 2**, first part. Let a plasma be in equilibrium in a region with a bounded cell. If almost every point lies on a
field line that closes or ends on held walls, and no admitted curve lowers the energy of a single line, then the
equilibrium is an absolute minimum. -/
theorem isMinimum_of_lineStable (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell)
    (hL : P.LinesClose) (hS : P.LineStable) : P.IsMinimum := by
  intro X hX
  rw [← sub_nonneg, hP.energy_sub_energy_id hb hX.1]
  refine integral_nonneg_of_lines hP.toIsBalanced.isFlux hb (hP.continuousOn_w hX.1) (hP.w_map_periodic hX.1) ?_
  filter_upwards [hL] with a ha
  obtain ⟨c, T, hc, hac⟩ := ha
  refine ⟨c, T, hc, hac, ?_⟩
  rw [← lineEnergy_of_isAdmissible hP.toIsBalanced hX hc]
  exact hS c T hc _ _ (isCompetitor_of_isAdmissible hP.toIsBalanced hX hc)

/-- **Theorem 2**, second part. Let a plasma be in equilibrium in a region with a bounded cell. If almost every point lies on a
field line that closes or ends on held walls, the energy that an admissible map can release is at most the upper integral
`∫ sup (-F_C) dΨ`. -/
theorem energy_release_le (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell)
    (hL : P.LinesClose) {X : Space → Space} (hX : P.region.IsAdmissible X) :
    ENNReal.ofReal (P.energy id - P.energy X) ≤ upperIntegral P.region.cell P.lineRelease := by
  refine le_iInf₂ fun g hg => ?_
  rw [← neg_sub, hP.energy_sub_energy_id hb hX.1]
  refine neg_integral_le_of_lines hP.toIsBalanced.isFlux hb hL (hP.continuousOn_w hX.1) (hP.w_map_periodic hX.1)
    hg.1 fun a ha c T hc hac => ?_
  rw [← lineEnergy_of_isAdmissible hP.toIsBalanced hX hc]
  refine le_trans ?_ (hg.2 a ha)
  exact le_iSup₂_of_le c T <| le_iSup_of_le ⟨hc, hac⟩ <| le_iSup₂_of_le _ _ <|
    le_iSup_of_le (isCompetitor_of_isAdmissible hP.toIsBalanced hX hc) le_rfl

end PlasmaEnergy
