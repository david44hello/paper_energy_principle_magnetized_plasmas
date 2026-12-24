-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.TheoremTwo
public import PlasmaEnergy.WallCharts
public import PlasmaEnergy.Tube

public section

/-!
# Theorem 12: shortest field lines and least energy
-/

open scoped ContDiff Topology ENNReal
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma}

namespace ShortestPaths

open FieldLines

variable {φ : ℝ → Space → Space} {V A V' A' : Set (ℝ × ℝ)} {χ χ' : ℝ × ℝ → Space}

/-! ### Trajectories that touch the wall -/

theorem isTraj_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) : IsTraj P c T := fun s hs => by
  rw [uIcc_of_le hc.pos.le] at *
  exact ⟨hc.hasDerivWithinAt s hs, hc.mem s hs⟩

theorem isTraj_flow (hφ : IsFlowOn P P.region.carrier φ) {a : Space} {t : ℝ}
    (h : ∀ s ∈ uIcc 0 t, φ s a ∈ P.region.carrier) : IsTraj P (fun s => φ s a) t := fun s hs =>
  ⟨(hφ.hasDerivAt a s (h s hs)).hasDerivWithinAt, h s hs⟩

theorem flow_neg (hφ : IsFlowOn P P.region.carrier φ) (t : ℝ) (a : Space) : φ (-t) (φ t a) = a := by
  rw [← hφ.add, neg_add_cancel, hφ.zero]

/-- A field line that meets the wall at an inner point of its path is tangent to the wall there. -/
theorem fderiv_eq_zero_of_touch {c : ℝ → Space} {T s : ℝ} (hc : IsTraj P c T) (hs : s ∈ Ioo 0 T) {g : Space → ℝ}
    (hg : IsWallFunction P.region.carrier (c s) g) : fderiv ℝ g (c s) (P.field (c s)) = 0 := by
  have hT : uIcc 0 T = Icc 0 T := uIcc_of_le (hs.1.trans hs.2).le
  have hn : uIcc 0 T ∈ 𝓝 s := by rw [hT]; exact Icc_mem_nhds hs.1 hs.2
  have hd : HasDerivAt c (P.field (c s)) s := (hc s (mem_of_mem_nhds hn)).1.hasDerivAt hn
  have h1 : HasDerivAt (fun r => g (c r)) (fderiv ℝ g (c s) (P.field (c s))) s :=
    (hg.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd
  have hmax : IsLocalMax (fun r => g (c r)) s := by
    filter_upwards [hn, hd.continuousAt.eventually hg.2.2.2] with r hr h2
    rw [hg.2.1]
    exact h2.1 (hc r hr).2
  exact hmax.hasDerivAt_eq_zero h1

/-- The image of the measurable set `A` is a part of the smooth wall of `D`, with the parameters `χ`. -/
structure IsWallPiece (D : Set Space) (V A : Set (ℝ × ℝ)) (χ : ℝ × ℝ → Space) : Prop where
  isOpen : IsOpen V
  contDiffOn : ContDiffOn ℝ 1 χ V
  measurableSet : MeasurableSet A
  subset : A ⊆ V
  injOn : InjOn χ A
  mem : ∀ y ∈ A, χ y ∈ D
  mem_frontier : ∀ y ∈ A, χ y ∈ frontier D
  wall : ∀ y ∈ A, ∃ g, IsWallFunction D (χ y) g ∧ ∀ v, fderiv ℝ g (χ y) (fderiv ℝ χ y v) = 0

/-- The points of the wall through which the field has a flux are not inner points of the path of a line. -/
theorem ne_of_flux (hW : IsWallPiece P.region.carrier V A χ) {y : ℝ × ℝ} (hy : y ∈ A)
    (hf : fluxDensity χ P.field y ≠ 0) {c : ℝ → Space} {T s : ℝ} (hc : IsTraj P c T) (hs : s ∈ Ioo 0 T) :
    c s ≠ χ y := by
  intro h
  obtain ⟨g, hg, hv⟩ := hW.wall y hy
  have h1 := fderiv_eq_zero_of_touch hc hs (g := g) (by rw [h]; exact hg)
  rw [h] at h1
  exact hf (fluxDensity_eq_zero hg.2.2.1 hv h1)

/-! ### Tubes of field lines -/

/-- The parameters of the points of the wall through which the field has a flux. -/
@[expose] def front (P : Plasma) (A : Set (ℝ × ℝ)) (χ : ℝ × ℝ → Space) : Set (ℝ × ℝ) :=
  {y | y ∈ A ∧ fluxDensity χ P.field y ≠ 0}

/-- The pairs `(y, t)` such that the line that starts at the point `χ y` of the wall stays in the region until the
time `t`. -/
@[expose] def tube (P : Plasma) (φ : ℝ → Space → Space) (A : Set (ℝ × ℝ)) (χ : ℝ × ℝ → Space) :
    Set ((ℝ × ℝ) × ℝ) :=
  {q | q.1 ∈ front P A χ ∧ 0 < q.2 ∧ ∀ s ∈ uIcc 0 q.2, φ s (χ q.1) ∈ P.region.carrier}

/-- The pairs `(y, t)` such that the line that starts at the point `χ y` of the wall stays in the region until the
time `t` and does not meet a held wall after its start. -/
@[expose] def freeTube (P : Plasma) (φ : ℝ → Space → Space) (A : Set (ℝ × ℝ)) (χ : ℝ × ℝ → Space) :
    Set ((ℝ × ℝ) × ℝ) :=
  {q | q ∈ tube P φ A χ ∧ ∀ s ∈ Ioc 0 q.2, φ s (χ q.1) ∉ P.region.held}

theorem freeTube_subset : freeTube P φ A χ ⊆ tube P φ A χ := fun _ h => h.1

theorem not_lt_of_tube (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    {q q' : (ℝ × ℝ) × ℝ} (hq : q ∈ tube P φ A χ) (hq' : q' ∈ tube P φ A' χ')
    (h : φ q.2 (χ q.1) = φ q'.2 (χ' q'.1)) : ¬ q.2 < q'.2 := by
  intro hlt
  have h1 := isTraj_flow hφ hq'.2.2
  refine ne_of_flux hW hq.1.1 hq.1.2 h1 (s := q'.2 - q.2) ⟨by linarith, by linarith [hq.2.1]⟩ ?_
  rw [← flow_neg hφ q.2 (χ q.1), h, ← hφ.add]
  congr 1
  ring

/-- Every point is reached from the wall at one time and from one point only. -/
theorem eq_of_tube (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hW' : IsWallPiece P.region.carrier V' A' χ')
    {q q' : (ℝ × ℝ) × ℝ} (hq : q ∈ tube P φ A χ) (hq' : q' ∈ tube P φ A' χ')
    (h : φ q.2 (χ q.1) = φ q'.2 (χ' q'.1)) : q.2 = q'.2 ∧ χ q.1 = χ' q'.1 := by
  have h1 : q.2 = q'.2 :=
    le_antisymm (not_lt.1 (not_lt_of_tube hφ hW' hq' hq h.symm)) (not_lt.1 (not_lt_of_tube hφ hW hq hq' h))
  refine ⟨h1, ?_⟩
  rw [← flow_neg hφ q.2 (χ q.1), h, h1, flow_neg hφ]

theorem injOn_tube (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ) :
    InjOn (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) (tube P φ A χ) := fun q hq q' hq' h => by
  obtain ⟨h1, h2⟩ := eq_of_tube hφ hW hW hq hq' h
  exact Prod.ext (hW.injOn hq.1.1 hq'.1.1 h2) h1

theorem disjoint_tube (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hW' : IsWallPiece P.region.carrier V' A' χ') (h : Disjoint (χ '' A) (χ' '' A')) :
    Disjoint ((fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) '' tube P φ A χ)
      ((fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ' q.1)) '' tube P φ A' χ') := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h1⟩
  exact disjoint_left.1 h ⟨q.1, hq.1.1, rfl⟩ ⟨q'.1, hq'.1.1, (eq_of_tube hφ hW hW' hq hq' h1.symm).2.symm⟩

/-! ### Measurability -/

theorem measurable_indicator {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    {f : X → E} (hf : ContinuousOn f S) : Measurable (S.indicator f) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const hS

theorem IsWallPiece.continuousOn {D : Set Space} (hW : IsWallPiece D V A χ) : ContinuousOn χ A :=
  hW.contDiffOn.continuousOn.mono hW.subset

theorem IsWallPiece.continuousOn_flux (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) : ContinuousOn (fluxDensity χ P.field) A := by
  have h1 : ContinuousOn (fderiv ℝ χ) A :=
    (hW.contDiffOn.continuousOn_fderiv_of_isOpen hW.isOpen le_rfl).mono hW.subset
  have h2 : ContinuousOn (fun y => P.field (χ y)) A := hF.comp hW.continuousOn hW.mem
  have h3 : ∀ v, ContinuousOn (fun y => fderiv ℝ χ y v) A := fun v => h1.clm_apply continuousOn_const
  have h4 : ∀ i j : Fin 3, ContinuousOn
      (fun y => (![fderiv ℝ χ y (1, 0), fderiv ℝ χ y (0, 1), P.field (χ y)] j) i) A := by
    intro i j
    have h5 : ∀ {f : ℝ × ℝ → Space}, ContinuousOn f A → ContinuousOn (fun y => f y i) A := fun hf =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf
    fin_cases j
    · exact h5 (h3 _)
    · exact h5 (h3 _)
    · exact h5 h2
  have h5 : fluxDensity χ P.field = fun y => |(Matrix.of fun i j : Fin 3 =>
      (![fderiv ℝ χ y (1, 0), fderiv ℝ χ y (0, 1), P.field (χ y)] j) i).det| := rfl
  rw [h5]
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  exact ((((((((h4 0 0).mul (h4 1 1)).mul (h4 2 2)).sub (((h4 0 0).mul (h4 1 2)).mul (h4 2 1))).sub
    (((h4 0 1).mul (h4 1 0)).mul (h4 2 2))).add (((h4 0 1).mul (h4 1 2)).mul (h4 2 0))).add
    (((h4 0 2).mul (h4 1 0)).mul (h4 2 1))).sub (((h4 0 2).mul (h4 1 1)).mul (h4 2 0))).abs

theorem measurableSet_front (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) : MeasurableSet (front P A χ) := by
  have h1 : front P A χ = A.indicator (fluxDensity χ P.field) ⁻¹' {0}ᶜ := by
    ext y
    by_cases hy : y ∈ A <;> simp [front, hy]
  rw [h1]
  exact measurable_indicator hW.measurableSet (hW.continuousOn_flux hF) (measurableSet_singleton 0).compl

theorem measurableSet_tube (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) (hD : IsClosed P.region.carrier) :
    MeasurableSet (tube P φ A χ) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, A.indicator χ q.1) :=
    measurable_snd.prodMk ((measurable_indicator hW.measurableSet hW.continuousOn).comp measurable_fst)
  have h2 := h1 (measurableSet_traj hφ.contDiff.continuous hD isClosed_empty)
  convert (((measurableSet_front hW hF).preimage measurable_fst).inter
    (measurableSet_Ioi.preimage measurable_snd)).inter h2 using 1
  ext ⟨y, t⟩
  constructor
  · rintro ⟨hy, ht, h⟩
    refine ⟨⟨hy, ht⟩, fun s hs => ⟨?_, notMem_empty _⟩⟩
    simp only [indicator_of_mem hy.1]
    exact h s hs
  · rintro ⟨⟨hy, ht⟩, h⟩
    refine ⟨hy, ht, fun s hs => ?_⟩
    have h3 := (h s hs).1
    simpa only [indicator_of_mem hy.1] using h3

theorem measurableSet_freeTube (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) (hD : IsClosed P.region.carrier) (hH : IsClosed P.region.held) :
    MeasurableSet (freeTube P φ A χ) := by
  have h1 : Measurable (A.indicator χ) := measurable_indicator hW.measurableSet hW.continuousOn
  have h2 : ∀ n : ℕ, Measurable fun q : (ℝ × ℝ) × ℝ =>
      (q.2 - q.2 / (n + 1), φ (q.2 / (n + 1)) (A.indicator χ q.1)) := fun n =>
    (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => q.2 - q.2 / (n + 1)).prodMk
      (hφ.contDiff.continuous.measurable.comp
        ((by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => q.2 / (n + 1)).prodMk (h1.comp measurable_fst)))
  have h3 := fun n : ℕ => h2 n (measurableSet_traj hφ.contDiff.continuous isClosed_univ hH)
  convert (measurableSet_tube hφ hW hF hD).inter (MeasurableSet.iInter h3) using 1
  ext ⟨y, t⟩
  simp only [freeTube, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  refine and_congr_right fun hq => ?_
  have hy : A.indicator χ y = χ y := indicator_of_mem hq.1.1 _
  have ht : 0 < t := hq.2.1
  simp only [hy, ← hφ.add]
  constructor
  · intro h n s hs
    have h4 : 0 < t / (n + 1) := by positivity
    have h5 : t / (n + 1) ≤ t := div_le_self ht.le (by linarith [n.cast_nonneg (α := ℝ)])
    rw [uIcc_of_le (by linarith)] at hs
    exact ⟨mem_univ _, h _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · intro h s hs
    obtain ⟨n, hn⟩ := exists_nat_gt (t / s)
    have h4 : t / (n + 1) < s := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hs.1] at hn
      nlinarith [hs.1]
    have h5 := (h n (s - t / (n + 1)) (by
      rw [uIcc_of_le (by linarith [hs.2])]
      exact ⟨by linarith, by linarith [hs.2]⟩)).2
    rwa [sub_add_cancel] at h5

/-! ### Integrals over tubes -/

/-- The integral over a tube, as an integral of a measurable function over all pairs `(y, t)`. -/
theorem lintegral_image (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) {Ω : Set ((ℝ × ℝ) × ℝ)} (hΩ : MeasurableSet Ω)
    (hsub : Ω ⊆ tube P φ A χ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∃ h : (ℝ × ℝ) × ℝ → ℝ≥0∞, Measurable h ∧
      (∀ q ∈ Ω, h q = ENNReal.ofReal (fluxDensity χ P.field q.1) * f (φ q.2 (χ q.1))) ∧ (∀ q ∉ Ω, h q = 0) ∧
      ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) '' Ω, f a = ∫⁻ q, h q := by
  have h1 : Measurable (A.indicator χ) := measurable_indicator hW.measurableSet hW.continuousOn
  have h2 : Measurable (A.indicator (fluxDensity χ P.field)) :=
    measurable_indicator hW.measurableSet (hW.continuousOn_flux hF)
  have h3 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (A.indicator (fluxDensity χ P.field) q.1) * f (φ q.2 (A.indicator χ q.1)) :=
    (h2.comp measurable_fst).ennreal_ofReal.mul (hf.comp (hφ.contDiff.continuous.measurable.comp
      (measurable_snd.prodMk (h1.comp measurable_fst))))
  have h4 : ∀ q ∈ Ω, ENNReal.ofReal (A.indicator (fluxDensity χ P.field) q.1) * f (φ q.2 (A.indicator χ q.1)) =
      ENNReal.ofReal (fluxDensity χ P.field q.1) * f (φ q.2 (χ q.1)) := fun q hq => by
    rw [indicator_of_mem (hsub hq).1.1, indicator_of_mem (hsub hq).1.1]
  refine ⟨_, h3.indicator hΩ, fun q hq => ?_, fun q hq => indicator_of_notMem hq _, ?_⟩
  · rw [indicator_of_mem hq, h4 q hq]
  · rw [lintegral_indicator hΩ, lintegral_tube hφ hF hW.isOpen hW.contDiffOn hΩ
      (fun q hq => ⟨hW.subset (hsub hq).1.1, (hsub hq).2.2⟩) ((injOn_tube hφ hW).mono hsub) hf]
    exact (setLIntegral_congr_fun hΩ h4).symm

/-- The integral over a tube, line by line. -/
theorem lintegral_lines (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) {Ω : Set ((ℝ × ℝ) × ℝ)} (hΩ : MeasurableSet Ω)
    (hsub : Ω ⊆ tube P φ A χ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) '' Ω, f a =
      ∫⁻ y, ENNReal.ofReal (fluxDensity χ P.field y) * ∫⁻ t in {t | (y, t) ∈ Ω}, f (φ t (χ y)) := by
  obtain ⟨h, hm, h1, h2, h3⟩ := lintegral_image hφ hW hF hΩ hsub hf
  rw [h3, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have h4 : MeasurableSet {t | (y, t) ∈ Ω} := measurable_prodMk_left hΩ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator h4]
  refine lintegral_congr fun t => ?_
  by_cases ht : (y, t) ∈ Ω
  · rw [indicator_of_mem (show t ∈ {t | (y, t) ∈ Ω} from ht), h1 _ ht]
  · rw [indicator_of_notMem (show t ∉ {t | (y, t) ∈ Ω} from ht), h2 _ ht]

/-- A set of volume zero is met by almost every line of a tube in a set of times of measure zero only. -/
theorem ae_ae_notMem (hφ : IsFlowOn P P.region.carrier φ) (hW : IsWallPiece P.region.carrier V A χ)
    (hF : ContinuousOn P.field P.region.carrier) {Ω : Set ((ℝ × ℝ) × ℝ)} (hΩ : MeasurableSet Ω)
    (hsub : Ω ⊆ tube P φ A χ) {Z : Set Space} (hZ : volume Z = 0) :
    ∀ᵐ y : ℝ × ℝ, ∀ᵐ t : ℝ, (y, t) ∈ Ω → φ t (χ y) ∉ Z := by
  obtain ⟨Z', hZZ, hZm, hZ0⟩ := exists_measurable_superset_of_null hZ
  obtain ⟨h, hm, h1, h2, h3⟩ := lintegral_image hφ hW hF hΩ hsub (f := Z'.indicator 1)
    (measurable_one.indicator hZm)
  have h4 : ∫⁻ q, h q = 0 := by
    rw [← h3, ← nonpos_iff_eq_zero]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    rw [lintegral_indicator_one hZm, hZ0]
  have h5 := (lintegral_eq_zero_iff hm).1 h4
  rw [Measure.volume_eq_prod] at h5
  refine Measure.ae_ae_of_ae_prod (p := fun q => q ∈ Ω → φ q.2 (χ q.1) ∉ Z) ?_
  filter_upwards [h5] with q hq hqΩ hqZ
  rw [h1 q hqΩ, indicator_of_mem (hZZ hqZ)] at hq
  have h6 : 0 < fluxDensity χ P.field q.1 := lt_of_le_of_ne (abs_nonneg _) (hsub hqΩ).1.2.symm
  simp only [Pi.one_apply, mul_one, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hq
  exact absurd hq (not_le.2 h6)

/-! ### The tubes fill the region -/

/-- The atlas of the smooth part of the wall. -/
theorem exists_pieces {D : Set Space} (hD : IsClosed D) : ∃ (V A : ℕ → Set (ℝ × ℝ)) (χ : ℕ → ℝ × ℝ → Space),
    (∀ k, IsWallPiece D (V k) (A k) (χ k)) ∧ (∀ j k, j ≠ k → Disjoint (χ j '' A j) (χ k '' A k)) ∧
      ∀ p ∈ frontier D, (∃ g, IsWallFunction D p g) → ∃ k, ∃ y ∈ A k, χ k y = p := by
  obtain ⟨V, A, χ, h1, h2, h3, h4⟩ := exists_wall_atlas hD
  have h5 : ∀ k, ∀ y ∈ A k, χ k y ∈ frontier D := fun k y hy => by
    have h6 : χ k y ∈ ⋃ k, χ k '' A k := mem_iUnion.2 ⟨k, y, hy, rfl⟩
    rw [h3] at h6
    exact h6.1
  refine ⟨V, A, χ, fun k => ?_, h2, fun p hp hg => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 k
    exact ⟨a1, a2, a3, a4, a5, fun y hy => hD.frontier_subset (h5 k y hy), h5 k, h4 k⟩
  · have h6 : p ∈ ⋃ k, χ k '' A k := by rw [h3]; exact ⟨hp, hg⟩
    obtain ⟨k, y, hy, h7⟩ := mem_iUnion.1 h6
    exact ⟨k, y, hy, h7⟩

/-- Almost every point is reached from the wall on a line that crosses the wall at its start. -/
theorem ae_mem_iUnion_tube (hP : P.IsBalanced) (hφ : IsFlowOn P P.region.carrier φ)
    (hw : HasPiecewiseSmoothWall P.region.carrier)
    (hL : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T)
    {V A : ℕ → Set (ℝ × ℝ)} {χ : ℕ → ℝ × ℝ → Space} (hW : ∀ k, IsWallPiece P.region.carrier (V k) (A k) (χ k))
    (hA : ∀ p ∈ frontier P.region.carrier, (∃ g, IsWallFunction P.region.carrier p g) → ∃ k, ∃ y ∈ A k, χ k y = p) :
    ∀ᵐ a ∂volume.restrict P.region.carrier,
      a ∈ ⋃ k, (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ k q.1)) '' freeTube P φ (A k) (χ k) := by
  obtain ⟨edge, he, hw⟩ := hw
  have hG := hP.region_regular
  have n1 : ∀ᵐ a, a ∉ P.region.held :=
    measure_eq_zero_iff_ae_notMem.1 (measure_mono_null hG.held_subset hG.volume_frontier)
  have n2 : ∀ᵐ a, ∀ k, a ∉ range fun q : ℝ × ℝ => φ q.1 (edge k q.2) := ae_all_iff.2 fun k =>
    measure_eq_zero_iff_ae_notMem.1 (volume_flow_curve_eq_zero hφ.contDiff (he k))
  have n3 : ∀ᵐ a, ∀ k, a ∉ (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ k q.1)) '' {q | q.1 ∈ A k ∧
      fluxDensity (χ k) P.field q.1 = 0 ∧ ∀ s ∈ uIcc 0 q.2, φ s (χ k q.1) ∈ P.region.carrier} :=
    ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (volume_tube_eq_zero hφ (hW k).isOpen (hW k).contDiffOn
      (fun q hq => ⟨(hW k).subset hq.1, hq.2.2⟩) fun q hq => hq.2.1)
  filter_upwards [hL, ae_restrict_of_ae n1, ae_restrict_of_ae n2, ae_restrict_of_ae n3] with a ha h1 h2 h3
  obtain ⟨c, T, ⟨hc, h0, hT⟩, s, hs, rfl⟩ := ha
  have hs' : s ∈ Ioo 0 T := ⟨lt_of_le_of_ne hs.1 fun h => h1 (h ▸ h0), lt_of_le_of_ne hs.2 fun h => h1 (h ▸ hT)⟩
  have hcT := isTraj_line hc
  have hcφ : ∀ r ∈ Icc 0 T, c r = φ r (c 0) := fun r hr =>
    hφ.eq c T hcT (fun r hr => (hcT r hr).2) r (by rwa [uIcc_of_le hc.pos.le])
  have hD : ∀ r ∈ uIcc 0 s, φ r (c 0) ∈ P.region.carrier := fun r hr => by
    rw [uIcc_of_le hs.1] at hr
    rw [← hcφ r ⟨hr.1, hr.2.trans hs.2⟩]
    exact hc.mem r ⟨hr.1, hr.2.trans hs.2⟩
  rcases hw _ (hG.held_subset h0) with hg | ⟨k, r, hr⟩
  · obtain ⟨k, y, hy, hyc⟩ := hA _ (hG.held_subset h0) hg
    by_cases hf : fluxDensity (χ k) P.field y = 0
    · exact absurd ⟨(y, s), ⟨hy, hf, by simpa only [hyc] using hD⟩, by simp only [hyc, hcφ s hs]⟩ (h3 k)
    · refine mem_iUnion.2 ⟨k, (y, s), ⟨⟨⟨hy, hf⟩, hs'.1, by simpa only [hyc] using hD⟩, fun r hr => ?_⟩,
        by simp only [hyc, hcφ s hs]⟩
      have h4 : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_lt hs'.2⟩
      simp only [hyc, ← hcφ r (Ioo_subset_Icc_self h4)]
      exact hc.inner_notMem_held r h4
  · exact absurd ⟨(s, r), by simp only [hr, hcφ s hs]⟩ (h2 k)

/-! ### One line and its partner -/

/-- The function `g` on `D`, and zero outside of `D`, with values in `[0, ∞]`. -/
@[expose] noncomputable def density (D : Set Space) (g : Space → ℝ) : Space → ℝ≥0∞ :=
  D.indicator fun a => ENNReal.ofReal (g a)

theorem measurable_density {D : Set Space} (hD : IsClosed D) {g : Space → ℝ} (hg : ContinuousOn g D) :
    Measurable (density D g) := by
  have h1 : density D g = fun a => ENNReal.ofReal (D.indicator g a) := by
    ext a
    by_cases ha : a ∈ D <;> simp [density, ha]
  rw [h1]
  exact (measurable_indicator hD.measurableSet hg).ennreal_ofReal

/-- The integral of a continuous function along a line. -/
theorem lintegral_density_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) {g : Space → ℝ}
    (hg : ContinuousOn g P.region.carrier) (h0 : ∀ a, 0 ≤ g a) :
    ∫⁻ t in Ioo 0 T, density P.region.carrier g (c t) = ENNReal.ofReal (∫ t in (0 : ℝ)..T, g (c t)) := by
  have h1 : ContinuousOn (fun t => g (c t)) (Icc 0 T) := hg.comp (TheoremTwo.continuousOn_line hc) hc.mem
  rw [intervalIntegral.integral_of_le hc.pos.le, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
    ((h1.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) (ae_of_all _ fun t => h0 _)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => indicator_of_mem (hc.mem t (Ioo_subset_Icc_self ht)) _

/-- The plasma with another field. -/
abbrev withField (P : Plasma) (B : Space → Space) : Plasma := {P with field := B}

theorem isFlux_withField (hP : P.IsBalanced) (hper : P.region.periods = ⊥) {B : Space → Space}
    (hB : P.HasSameConnections B) : (withField P B).region.IsFlux (withField P B).field :=
  ⟨hP.region_regular, hB.smooth, fun a _ p hp => by
    have h1 : p ∈ P.region.periods := hp
    rw [hper, AddSubgroup.mem_bot] at h1
    rw [h1, add_zero], hB.divergence_free⟩

/-- The length of a line of the field is the integral of `|F|²` over its time. -/
theorem fieldLength_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    fieldLength P.field c T = ∫ t in (0 : ℝ)..T, ‖P.field (c t)‖ ^ 2 := by
  refine intervalIntegral.integral_congr_Ioo_of_le hc.pos.le fun t ht => ?_
  have h1 := ((hc.hasDerivWithinAt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  simp only [h1, sq]

/-- The length of a line of another field, with its parameter scaled to the interval `[0, T]`. -/
theorem fieldLength_rescale {B : Space → Space} {c' : ℝ → Space} {T T' : ℝ} (hT : 0 < T)
    (hc : (withField P B).IsLine c' T') :
    fieldLength P.field (fun t => c' (t * (T' / T))) T = ∫ t in (0 : ℝ)..T', ‖P.field (c' t)‖ * ‖B (c' t)‖ := by
  have hκ : 0 < T' / T := div_pos hc.pos hT
  have h1 : fieldLength P.field (fun t => c' (t * (T' / T))) T =
      ∫ t in (0 : ℝ)..T, (T' / T) • (‖P.field (c' (t * (T' / T)))‖ * ‖B (c' (t * (T' / T)))‖) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hT.le fun t ht => ?_
    have h2 : t * (T' / T) ∈ Ioo 0 T' := by
      refine ⟨mul_pos ht.1 hκ, ?_⟩
      calc t * (T' / T) < T * (T' / T) := mul_lt_mul_of_pos_right ht.2 hκ
        _ = T' := mul_div_cancel₀ _ hT.ne'
    have h3 : HasDerivAt c' (B (c' (t * (T' / T)))) (t * (T' / T)) :=
      (hc.hasDerivWithinAt _ (Ioo_subset_Icc_self h2)).hasDerivAt (Icc_mem_nhds h2.1 h2.2)
    have h4 : HasDerivAt (fun r : ℝ => r * (T' / T)) (T' / T) t := by
      simpa using (hasDerivAt_id t).mul_const (T' / T)
    have h5 := (h3.scomp t h4).deriv
    simp only [Function.comp_def] at h5
    simp only [h5, norm_smul, Real.norm_of_nonneg hκ.le, smul_eq_mul]
    ring
  rw [h1, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_right (f := fun s => ‖P.field (c' s)‖ * ‖B (c' s)‖), zero_mul,
    mul_div_cancel₀ _ hT.ne']

/-- A deformation keeps its meaning when the parameter is scaled to the interval `[0, T]`. -/
theorem canDeform_rescale {D : Set Space} {c c' : ℝ → Space} {T T' : ℝ} (hT : 0 < T)
    (h : CanDeform D 1 (fun r => c (r * T)) fun r => c' (r * T')) :
    CanDeform D T c fun t => c' (t * (T' / T)) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have hm : ∀ t ∈ Icc 0 T, t / T ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  refine ⟨fun r t => H r (t / T), ?_, fun r hr t ht => h2 r hr _ (hm t ht), fun t ht => ?_, fun r hr => ?_⟩
  · exact h1.comp (f := fun q : ℝ × ℝ => (q.1, q.2 / T)) (by fun_prop) fun q hq => ⟨hq.1, hm _ hq.2⟩
  · obtain ⟨h5, h6⟩ := h3 _ (hm t ht)
    refine ⟨?_, ?_⟩
    · simp only [h5, div_mul_cancel₀ _ hT.ne']
    · simp only [h6]
      congr 1
      ring
  · obtain ⟨h5, h6⟩ := h4 r hr
    refine ⟨?_, ?_⟩
    · simpa using h5
    · simpa [div_self hT.ne'] using h6

/-- The integral of `|F|²` along a line that is shortest is at most the integral of `|F| |B|` along the line of the
field `B` that starts at the same point of the wall. -/
theorem line_le {B : Space → Space} {ψ : ℝ → Space → Space} (hP : P.IsBalanced) (hB : P.HasSameConnections B)
    (hφ : IsFlowOn P P.region.carrier φ) (hψ : IsFlowOn (withField P B) (withField P B).region.carrier ψ)
    (hW : IsWallPiece P.region.carrier V A χ) {y : ℝ × ℝ} {t : ℝ} (hyt : (y, t) ∈ freeTube P φ A χ)
    (hyB : y ∈ front (withField P B) A χ) {c : ℝ → Space} {T : ℝ} (hc : P.IsTiedLine c T)
    (ha : φ t (χ y) ∈ c '' Icc 0 T) (hS : P.IsShortest c T) {c' : ℝ → Space} {T' : ℝ}
    (hc' : (withField P B).IsTiedLine c' T')
    (hd : CanDeform P.region.carrier 1 (fun r => c (r * T)) fun r => c' (r * T')) :
    ∫⁻ s in {s | (y, s) ∈ freeTube P φ A χ}, density P.region.carrier (fun a => ‖P.field a‖ ^ 2) (φ s (χ y)) ≤
      ∫⁻ s in {s | (y, s) ∈ tube (withField P B) ψ A χ},
        density P.region.carrier (fun a => ‖P.field a‖ * ‖B a‖) (ψ s (χ y)) := by
  obtain ⟨⟨hy, ht, htD⟩, hth⟩ := hyt
  obtain ⟨hl, h0, hT⟩ := hc
  obtain ⟨hl', h0', hT'⟩ := hc'
  simp only at ht htD hth
  have hcT := isTraj_line hl
  have hcφ : ∀ r ∈ Icc 0 T, c r = φ r (c 0) := fun r hr =>
    hφ.eq c T hcT (fun r hr => (hcT r hr).2) r (by rwa [uIcc_of_le hl.pos.le])
  obtain ⟨s, hs, hsa⟩ := ha
  have hst : c 0 = χ y := by
    rcases lt_trichotomy s t with h | h | h
    · refine absurd ?_ (hth (t - s) ⟨by linarith, by linarith [hs.1]⟩)
      have h1 : φ (t - s) (χ y) = c 0 := by
        rw [← flow_neg hφ s (c 0), ← hcφ s hs, hsa, ← hφ.add]
        congr 1
        ring
      rw [h1]
      exact h0
    · rw [← flow_neg hφ s (c 0), ← hcφ s hs, hsa, h, flow_neg hφ]
    · refine absurd ?_ (ne_of_flux hW hy.1 hy.2 hcT (s := s - t) ⟨by linarith, by linarith [hs.2]⟩)
      rw [hcφ _ ⟨by linarith, by linarith [hs.2]⟩, ← flow_neg hφ t (χ y), ← hsa, hcφ s hs, ← hφ.add]
      congr 1
      ring
  have hF := hP.smooth_field.continuousOn
  have hsec : {s | (y, s) ∈ freeTube P φ A χ} ⊆ Ioo 0 T := fun r hr => by
    refine ⟨hr.1.2.1, lt_of_not_ge fun h => ?_⟩
    refine hr.2 T ⟨hl.pos, h⟩ ?_
    simp only [← hst, ← hcφ T ⟨hl.pos.le, le_rfl⟩]
    exact hT
  have e1 : ∫⁻ s in {s | (y, s) ∈ freeTube P φ A χ},
      density P.region.carrier (fun a => ‖P.field a‖ ^ 2) (φ s (χ y)) ≤ ENNReal.ofReal (fieldLength P.field c T) := by
    refine (lintegral_mono_set hsec).trans ?_
    rw [fieldLength_line hl,
      ← lintegral_density_line hl (g := fun a => ‖P.field a‖ ^ 2) (hF.norm.pow 2) fun a => sq_nonneg _]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).le
    simp only [← hst, ← hcφ r (Ioo_subset_Icc_self hr)]
  have hstart : c' 0 = χ y := by
    obtain ⟨H, -, -, h3, h4⟩ := hd
    have h5 := (h3 0 ⟨le_rfl, zero_le_one⟩).2
    have h6 := (h4 1 ⟨zero_le_one, le_rfl⟩).1
    simp only [zero_mul] at h5 h6
    rw [← h5, h6, hst]
  obtain ⟨γ, hγ, hcγ⟩ := TheoremTwo.exists_smooth_line (P := withField P B) hB.smooth hl'
  have hκ : 0 < T' / T := div_pos hl'.pos hl.pos
  have hx : PiecewiseSmooth T fun t => c' (t * (T' / T)) := by
    refine TheoremTwo.piecewiseSmooth_of_eqOn (g := fun t => γ (t * (T' / T)))
      (hγ.comp (contDiff_id.mul contDiff_const)) fun r hr => hcγ ⟨mul_nonneg hr.1 hκ.le, ?_⟩
    calc r * (T' / T) ≤ T * (T' / T) := mul_le_mul_of_nonneg_right hr.2 hκ.le
      _ = T' := mul_div_cancel₀ _ hl.pos.ne'
  have e2 := hS _ hx (canDeform_rescale hl.pos hd)
  rw [fieldLength_rescale hl.pos hl'] at e2
  refine e1.trans ((ENNReal.ofReal_le_ofReal e2).trans ?_)
  have hcT' := isTraj_line hl'
  have hcψ : ∀ r ∈ Icc 0 T', c' r = ψ r (χ y) := fun r hr => by
    rw [← hstart]
    exact hψ.eq c' T' hcT' (fun r hr => (hcT' r hr).2) r (by rwa [uIcc_of_le hl'.pos.le])
  have h7 := lintegral_density_line hl' (g := fun a => ‖P.field a‖ * ‖B a‖) (hF.norm.mul hB.smooth.continuousOn.norm)
    fun a => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← h7]
  have h8 : Ioo 0 T' ⊆ {s | (y, s) ∈ tube (withField P B) ψ A χ} := fun r hr => by
    refine ⟨hyB, hr.1, fun s hs => ?_⟩
    rw [uIcc_of_le hr.1.le] at hs
    have h9 : s ∈ Icc 0 T' := ⟨hs.1, hs.2.trans hr.2.le⟩
    simp only [← hcψ s h9]
    exact hl'.mem s h9
  refine le_trans (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).le (lintegral_mono_set h8)
  simp only [← hcψ r (Ioo_subset_Icc_self hr)]

/-! ### The sum over all lines -/

theorem flux_withField {B : Space → Space} (hB : P.HasSameConnections B)
    (hW : IsWallPiece P.region.carrier V A χ) {y : ℝ × ℝ} (hy : y ∈ A) :
    fluxDensity χ (withField P B).field y = fluxDensity χ P.field y := by
  obtain ⟨g, hg, hv⟩ := hW.wall y hy
  exact fluxDensity_congr hg.2.2.1 hv (hB.normal _ (hW.mem_frontier y hy) g hg)

/-- The points of the region whose lines run from wall to wall and have partners among the lines of `B`. -/
@[expose] def IsGood (P : Plasma) (B : Space → Space) (a : Space) : Prop :=
  (∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T) ∧ ∀ c T, P.IsTiedLine c T → a ∈ c '' Icc 0 T →
    ∃ c' T', (withField P B).IsTiedLine c' T' ∧
      CanDeform P.region.carrier 1 (fun r => c (r * T)) fun r => c' (r * T')

/-- The comparison of the two fields in the tubes that belong to one piece of the wall. -/
theorem piece_le {B : Space → Space} {ψ : ℝ → Space → Space} (hP : P.IsBalanced) (hB : P.HasSameConnections B)
    (hφ : IsFlowOn P P.region.carrier φ) (hψ : IsFlowOn (withField P B) (withField P B).region.carrier ψ)
    (hW : IsWallPiece P.region.carrier V A χ) (hS : ∀ c T, P.IsTiedLine c T → P.IsShortest c T)
    (hgood : ∀ᵐ a ∂volume.restrict P.region.carrier, IsGood P B a) :
    ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) '' freeTube P φ A χ,
        density P.region.carrier (fun a => ‖P.field a‖ ^ 2) a ≤
      ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => ψ q.2 (χ q.1)) '' tube (withField P B) ψ A χ,
        density P.region.carrier (fun a => ‖P.field a‖ * ‖B a‖) a := by
  have hG := hP.region_regular
  have hF := hP.smooth_field.continuousOn
  have hBc := hB.smooth.continuousOn
  have m1 := measurableSet_freeTube hφ hW hF hG.isClosed hG.isClosed_held
  have hZ : volume {a | ¬(a ∈ P.region.carrier → IsGood P B a)} = 0 :=
    ae_iff.1 ((ae_restrict_iff' hG.measurableSet_carrier).1 hgood)
  rw [lintegral_lines hφ hW hF m1 freeTube_subset
      (measurable_density hG.isClosed (g := fun a => ‖P.field a‖ ^ 2) (hF.norm.pow 2)),
    lintegral_lines hψ hW hBc (measurableSet_tube hψ hW hBc hG.isClosed) subset_rfl
      (measurable_density hG.isClosed (g := fun a => ‖P.field a‖ * ‖B a‖) (hF.norm.mul hBc.norm))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ae_notMem hφ hW hF m1 freeTube_subset hZ] with y hy
  by_cases hne : ∃ t, (y, t) ∈ freeTube P φ A χ
  · obtain ⟨t₀, ht₀⟩ := hne
    have h0 : 0 < t₀ := ht₀.1.2.1
    have hmem : ∀ t ∈ Ioo 0 t₀, (y, t) ∈ freeTube P φ A χ := fun t ht =>
      ⟨⟨ht₀.1.1, ht.1, fun s hs => ht₀.1.2.2 s (by
        rw [uIcc_of_le ht.1.le] at hs
        rw [uIcc_of_le h0.le]
        exact ⟨hs.1, hs.2.trans ht.2.le⟩)⟩, fun s hs => ht₀.2 s ⟨hs.1, hs.2.trans ht.2.le⟩⟩
    have hnb : (ae (volume.restrict (Ioo 0 t₀))).NeBot := by
      rw [ae_restrict_neBot, Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.2 h0).ne'
    obtain ⟨t, ht, htm⟩ := ((ae_restrict_of_ae (s := Ioo 0 t₀) hy).and (ae_restrict_mem measurableSet_Ioo)).exists
    have ht1 := hmem t htm
    have ht2 := ht ht1
    simp only [not_not] at ht2
    obtain ⟨⟨c, T, hc, hac⟩, hpart⟩ := ht2 (ht1.1.2.2 t right_mem_uIcc)
    obtain ⟨c', T', hc', hd⟩ := hpart c T hc hac
    have hfl := flux_withField hB hW ht1.1.1.1
    have hyB : y ∈ front (withField P B) A χ := ⟨ht1.1.1.1, by rw [hfl]; exact ht1.1.1.2⟩
    rw [hfl]
    exact mul_le_mul' le_rfl (line_le hP hB hφ hψ hW ht1 hyB hc hac (hS c T hc) hc' hd)
  · have h1 : {t | (y, t) ∈ freeTube P φ A χ} = ∅ := eq_empty_of_forall_notMem fun t ht => hne ⟨t, ht⟩
    rw [h1, Measure.restrict_empty, lintegral_zero_measure, mul_zero]
    exact zero_le

/-- The integral of `|F|²` over the region is at most the integral of `|F| |B|`. -/
theorem lintegral_sq_le {B : Space → Space} (hP : P.IsBalanced) (hper : P.region.periods = ⊥)
    (hb : Bornology.IsBounded P.region.carrier) (hw : HasPiecewiseSmoothWall P.region.carrier)
    (hL : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T)
    (hS : ∀ c T, P.IsTiedLine c T → P.IsShortest c T) (hB : P.HasSameConnections B) :
    ∫⁻ a in P.region.carrier, density P.region.carrier (fun a => ‖P.field a‖ ^ 2) a ≤
      ∫⁻ a in P.region.carrier, density P.region.carrier (fun a => ‖P.field a‖ * ‖B a‖) a := by
  have hG := hP.region_regular
  have hF := hP.smooth_field.continuousOn
  have hBc := hB.smooth.continuousOn
  have hK : IsCompact P.region.carrier := Metric.isCompact_of_isClosed_isBounded hG.isClosed hb
  obtain ⟨φ, hφ⟩ := exists_isFlowOn hP.isFlux hK subset_rfl
  obtain ⟨ψ, hψ⟩ := exists_isFlowOn (P := withField P B) (isFlux_withField hP hper hB) hK subset_rfl
  obtain ⟨V, A, χ, hW, hdis, hcov⟩ := exists_pieces hG.isClosed
  have hgood : ∀ᵐ a ∂volume.restrict P.region.carrier, IsGood P B a := by
    filter_upwards [hL, hB.connects] with a h1 h2 using ⟨h1, h2⟩
  have h1 := (ae_restrict_iff' hG.measurableSet_carrier).1 (ae_mem_iUnion_tube hP hφ hw hL hW hcov)
  have hm : ∀ k, MeasurableSet
      ((fun q : (ℝ × ℝ) × ℝ => ψ q.2 (χ k q.1)) '' tube (withField P B) ψ (A k) (χ k)) := fun k => by
    refine (measurableSet_tube hψ (hW k) hBc hG.isClosed).image_of_continuousOn_injOn ?_ (injOn_tube hψ (hW k))
    exact hψ.contDiff.continuous.comp_continuousOn
      (continuousOn_snd.prodMk ((hW k).continuousOn.comp continuousOn_fst fun q hq => hq.1.1))
  calc ∫⁻ a in P.region.carrier, density P.region.carrier (fun a => ‖P.field a‖ ^ 2) a
      ≤ ∫⁻ a in ⋃ k, (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ k q.1)) '' freeTube P φ (A k) (χ k),
          density P.region.carrier (fun a => ‖P.field a‖ ^ 2) a := lintegral_mono_set' h1
    _ ≤ ∑' k, ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ k q.1)) '' freeTube P φ (A k) (χ k),
          density P.region.carrier (fun a => ‖P.field a‖ ^ 2) a := lintegral_iUnion_le _ _
    _ ≤ ∑' k, ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => ψ q.2 (χ k q.1)) '' tube (withField P B) ψ (A k) (χ k),
          density P.region.carrier (fun a => ‖P.field a‖ * ‖B a‖) a :=
        ENNReal.tsum_le_tsum fun k => piece_le hP hB hφ hψ (hW k) hS hgood
    _ = ∫⁻ a in ⋃ k, (fun q : (ℝ × ℝ) × ℝ => ψ q.2 (χ k q.1)) '' tube (withField P B) ψ (A k) (χ k),
          density P.region.carrier (fun a => ‖P.field a‖ * ‖B a‖) a :=
        (lintegral_iUnion hm (fun j k hjk => disjoint_tube hψ (hW j) (hW k) (hdis j k hjk)) _).symm
    _ ≤ ∫⁻ a in P.region.carrier, density P.region.carrier (fun a => ‖P.field a‖ * ‖B a‖) a := by
        refine lintegral_mono_set (iUnion_subset fun k => ?_)
        rintro _ ⟨q, hq, rfl⟩
        exact hq.2.2 q.2 right_mem_uIcc

/-- The integral of a continuous function that is not negative over a compact set. -/
theorem lintegral_density {D : Set Space} (hD : IsCompact D) {g : Space → ℝ} (hg : ContinuousOn g D)
    (h0 : ∀ a, 0 ≤ g a) : ∫⁻ a in D, density D g a = ENNReal.ofReal (∫ a in D, g a) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_compact hD) (ae_of_all _ h0)]
  exact setLIntegral_congr_fun hD.isClosed.measurableSet fun a ha => indicator_of_mem ha _

/-! ### Uniform pressure, no gravity -/

/-- The internal energy lies above its tangent. -/
theorem gas_tangent {g : Gas} (hg : g.IsRegular) {V V₀ : ℝ} (hV : 0 < V) (hV₀ : 0 < V₀) (s : ℝ) :
    g.energy V₀ s - g.pressure V₀ s * (V - V₀) ≤ g.energy V s := by
  have h1 : DifferentiableAt ℝ (fun V' => g.energy V' s) V₀ := by
    have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => g.energy q.1 q.2) (V₀, s) :=
      hg.contDiffOn.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hV₀, mem_univ _⟩)
    exact (h2.differentiableAt (by simp)).comp V₀ (f := fun V' : ℝ => (V', s)) (by fun_prop)
  have h3 : HasDerivAt (fun V' => g.energy V' s) (-g.pressure V₀ s) V₀ := by
    rw [Gas.pressure, neg_neg]
    exact h1.hasDerivAt
  rcases lt_trichotomy V₀ V with h | rfl | h
  · have h4 := (hg.convexOn s).le_slope_of_hasDerivAt hV₀ hV h h3
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h4
    linarith
  · simp
  · have h4 := (hg.convexOn s).slope_le_of_hasDerivAt hV hV₀ h h3
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h4
    linarith

/-- The function `w` for a uniform pressure without gravity. -/
theorem w_ge (hP : P.IsEquilibrium) (hff : P.IsForceFree) {a x v : Space} {J : ℝ} (ha : a ∈ P.region.carrier)
    (hx : x ∈ P.region.carrier) (hJ : 0 < J) :
    ‖P.field x‖ * ‖v‖ - ‖P.field a‖ ^ 2 ≤ P.w a x v J := by
  have hρ := hP.density_pos a ha
  have h1 := gas_tangent hP.gas_regular (div_pos hJ hρ) (one_div_pos.2 hρ) (P.entropy a)
  rw [← hP.state a ha] at h1
  have h2 : P.density a * (P.gas.energy (1 / P.density a) (P.entropy a) -
      P.pressure a * (J / P.density a - 1 / P.density a)) = P.density a * P.gas.energy (1 / P.density a) (P.entropy a)
        - P.pressure a * (J - 1) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hρ.le
  rw [h2] at h3
  have h4 : ‖P.field x‖ * ‖v‖ ≤ ‖v‖ ^ 2 / J / 2 + ‖P.field x‖ ^ 2 / 2 * J := by
    have h5 : ‖v‖ ^ 2 / J / 2 + ‖P.field x‖ ^ 2 / 2 * J - ‖P.field x‖ * ‖v‖ =
        (‖v‖ - J * ‖P.field x‖) ^ 2 / (2 * J) := by
      field_simp
      ring
    have h6 : 0 ≤ (‖v‖ - J * ‖P.field x‖) ^ 2 / (2 * J) := by positivity
    linarith
  rw [Plasma.w, Plasma.totalPressure, Plasma.totalPressure, hff.1 x hx a ha, hff.2 x hx a ha]
  linarith

/-- The energy of a shortest line does not decrease under an admissible map. -/
theorem lineEnergy_nonneg (hP : P.IsEquilibrium) (hff : P.IsForceFree) {X : Space → Space}
    (hX : P.region.IsAdmissible X) {c : ℝ → Space} {T : ℝ} (hc : P.IsTiedLine c T) (hS : P.IsShortest c T) :
    0 ≤ ∫ t in (0 : ℝ)..T, P.w (c t) (X (c t)) (fderiv ℝ X (c t) (P.field (c t))) (fderiv ℝ X (c t)).det := by
  obtain ⟨hl, h0, -⟩ := hc
  have hcomp := isCompetitor_of_isAdmissible hP.toIsBalanced hX hl
  have hdef : CanDeform P.region.carrier T c fun t => X (c t) := by
    obtain ⟨H, h1, h2, h3, h4⟩ := hcomp.deform
    refine ⟨H, h1, h2, h3, fun r hr => ⟨(h4 r hr).2 h0, ?_⟩⟩
    have h5 := (h4 r hr).1
    rw [(h4 r hr).2 h0] at h5
    exact sub_left_injective h5
  have h1 := hS _ hcomp.smooth_curve hdef
  rw [fieldLength_line hl] at h1
  have hcc := TheoremTwo.continuousOn_line hl
  have hF := hP.smooth_field.continuousOn
  have hu : uIcc 0 T = Icc 0 T := uIcc_of_le hl.pos.le
  have h2 : fieldLength P.field (fun t => X (c t)) T =
      ∫ t in (0 : ℝ)..T, ‖P.field (X (c t))‖ * ‖fderiv ℝ X (c t) (P.field (c t))‖ :=
    intervalIntegral.integral_congr_Ioo_of_le hl.pos.le fun t ht => by
      simp only [TheoremTwo.deriv_map hX.1.smooth hl ht]
  have i1 : IntervalIntegrable (fun t => ‖P.field (X (c t))‖ * ‖fderiv ℝ X (c t) (P.field (c t))‖) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hu]
    exact ((hF.comp hX.1.smooth.continuousOn hX.1.bijOn.mapsTo).norm.mul
      (hX.1.smooth.continuousOn_fderiv.clm_apply hF).norm).comp hcc hl.mem
  have i2 : IntervalIntegrable (fun t => ‖P.field (c t)‖ ^ 2) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hu]
    exact (hF.norm.pow 2).comp hcc hl.mem
  have i3 : IntervalIntegrable (fun t => P.w (c t) (X (c t)) (fderiv ℝ X (c t) (P.field (c t)))
      (fderiv ℝ X (c t)).det) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hu]
    exact (hP.continuousOn_w hX.1).comp hcc hl.mem
  have h3 := intervalIntegral.integral_mono_on hl.pos.le (i1.sub i2) i3 fun t ht =>
    w_ge hP hff (v := fderiv ℝ X (c t) (P.field (c t))) (hl.mem t ht) (hX.1.bijOn.mapsTo (hl.mem t ht))
      (hX.1.det_pos _ (hl.mem t ht))
  rw [intervalIntegral.integral_sub i1 i2, ← h2] at h3
  linarith

end ShortestPaths

open ShortestPaths

/-- **Theorem 12**, first part. Let the forces balance in a bounded region of `ℝ³` with a piecewise smooth wall, and let almost
every point lie on a field line that runs from wall to wall. If every such line is a shortest curve for the length
`∫ |B₀| dl` among the curves that can be deformed into it, then `B₀` has the least energy among all fields with the same
connections. That the field is force-free is not a separate hypothesis. -/
theorem isLeastField_of_isShortest (hP : P.IsBalanced) (hper : P.region.periods = ⊥)
    (hb : Bornology.IsBounded P.region.carrier) (hw : HasPiecewiseSmoothWall P.region.carrier)
    (hL : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T)
    (hS : ∀ c T, P.IsTiedLine c T → P.IsShortest c T) : P.IsLeastField := by
  intro B hB
  have hG := hP.region_regular
  have hF := hP.smooth_field.continuousOn
  have hBc : ContinuousOn B P.region.carrier := hB.smooth.continuousOn
  have hK : IsCompact P.region.carrier := Metric.isCompact_of_isClosed_isBounded hG.isClosed hb
  have h1 := lintegral_sq_le hP hper hb hw hL hS hB
  have h0 : ∀ a, 0 ≤ ‖P.field a‖ * ‖B a‖ := fun a => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [lintegral_density hK (g := fun a => ‖P.field a‖ ^ 2) (hF.norm.pow 2) fun a => sq_nonneg _,
    lintegral_density hK (g := fun a => ‖P.field a‖ * ‖B a‖) (hF.norm.mul hBc.norm) h0,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0)] at h1
  have i1 : IntegrableOn (fun a => ‖P.field a‖ ^ 2) P.region.carrier := (hF.norm.pow 2).integrableOn_compact hK
  have i2 : IntegrableOn (fun a => ‖B a‖ ^ 2) P.region.carrier := (hBc.norm.pow 2).integrableOn_compact hK
  have i3 : IntegrableOn (fun a => ‖P.field a‖ * ‖B a‖) P.region.carrier :=
    (hF.norm.mul hBc.norm).integrableOn_compact hK
  have h2 : ∫ a in P.region.carrier, ‖P.field a‖ * ‖B a‖ ≤
      ∫ a in P.region.carrier, (‖P.field a‖ ^ 2 + ‖B a‖ ^ 2) / 2 :=
    integral_mono i3 ((i1.add i2).div_const 2) fun a => by
      change ‖P.field a‖ * ‖B a‖ ≤ (‖P.field a‖ ^ 2 + ‖B a‖ ^ 2) / 2
      linarith [two_mul_le_add_sq ‖P.field a‖ ‖B a‖]
  rw [integral_div, integral_add i1 i2] at h2
  linarith

/-- **Theorem 12**, second part. Let a plasma of uniform pressure and without gravity be in equilibrium in a region with a
bounded cell, and let almost every point lie on a field line that runs from wall to wall. If every such line is a shortest
curve as in the first part, the equilibrium is an absolute minimum of the potential energy among all states that ideal
motion can reach. Here the wall need not be piecewise smooth, and the region may be periodic. -/
theorem isMinimum_of_isShortest (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell) (hff : P.IsForceFree)
    (hL : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T)
    (hS : ∀ c T, P.IsTiedLine c T → P.IsShortest c T) : P.IsMinimum := by
  intro X hX
  rw [← sub_nonneg, hP.energy_sub_energy_id hb hX.1]
  refine integral_nonneg_of_lines hP.toIsBalanced.isFlux hb (hP.continuousOn_w hX.1) (hP.w_map_periodic hX.1) ?_
  filter_upwards [hL] with a ⟨c, T, hc, ha⟩
  exact ⟨c, T, hc.1, ha, lineEnergy_nonneg hP hff hX hc (hS c T hc)⟩

end PlasmaEnergy
