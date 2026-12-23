-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.DrainCurve
public import PlasmaEnergy.CutMotion
public import PlasmaEnergy.Pointwise
public import PlasmaEnergy.Isothermal

public section

/-!
# Proposition 7: long field lines of an isothermal atmosphere can release energy
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace Drain

variable {g : Gas} {s : ℝ → ℝ} {γ b p₁ ρ₁ L₀ L₁ H : ℝ}

theorem layer_subset : (layer L₀ L₁ H ∅).carrier ⊆ (halfSpace L₀ L₁).carrier := fun _ ha => ha.1

theorem smoothUpTo_layer {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}
    (h : SmoothUpTo (halfSpace L₀ L₁).carrier f) : SmoothUpTo (layer L₀ L₁ H ∅).carrier f := by
  obtain ⟨U, hU, hDU, hf⟩ := h
  exact ⟨U, hU, layer_subset.trans hDU, hf⟩

/-- Every layer of the open atmosphere is in equilibrium. -/
theorem isEquilibrium_layer (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    (hP : (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium) : (isothermal g s b p₁ ρ₁ H L₀ L₁).IsEquilibrium where
  region_regular := layer_isRegular h₀ h₁ hH isClosed_empty (empty_subset _) (by simp)
  smooth_field := smoothUpTo_layer hP.smooth_field
  smooth_pressure := smoothUpTo_layer hP.smooth_pressure
  smooth_density := smoothUpTo_layer hP.smooth_density
  smooth_entropy := smoothUpTo_layer hP.smooth_entropy
  smooth_potential := smoothUpTo_layer hP.smooth_potential
  periodic := fun a ha p hp => hP.periodic a (layer_subset ha) p hp
  density_pos := fun a ha => hP.density_pos a (layer_subset ha)
  divergence_free := fun a ha => hP.divergence_free a (layer_subset ha)
  force_balance := fun a ha => hP.force_balance a (layer_subset ha)
  tangent := by
    intro a ha
    have h1 : a ∈ plates H := frontier_layer (L₀ := L₀) (L₁ := L₁) (held := ∅) hH ▸ ha.1
    have h2 : 0 ≤ a 2 ∧ a 2 ≤ H := by
      rcases h1 with h | h <;> rw [h]
      exacts [⟨le_rfl, hH.le⟩, ⟨hH.le, le_rfl⟩]
    have h3 : ∀ t : ℝ, (a + t • (isothermal g s b p₁ ρ₁ H L₀ L₁).field a) 2 = a 2 := fun t => by
      simp [isothermal, stratified]
    refine ⟨1, one_pos, fun t => a + t • (isothermal g s b p₁ ρ₁ H L₀ L₁).field a, by simp, fun t _ => ⟨?_, ?_⟩⟩
    · have h4 : (isothermal g s b p₁ ρ₁ H L₀ L₁).field (a + t • (isothermal g s b p₁ ρ₁ H L₀ L₁).field a) =
          (isothermal g s b p₁ ρ₁ H L₀ L₁).field a := by
        simp only [isothermal, stratified] at h3 ⊢
        rw [h3 t]
      rw [h4]
      simpa using ((hasDerivAt_id t).smul_const ((isothermal g s b p₁ ρ₁ H L₀ L₁).field a)).const_add a
    · show 0 ≤ (_ : Space) 2 ∧ (_ : Space) 2 ≤ H
      rw [h3 t]; exact h2
  gas_regular := hP.gas_regular
  pressure_pos := fun a ha => hP.pressure_pos a (layer_subset ha)
  state := fun a ha => hP.state a (layer_subset ha)

theorem isHorizontal_layer (hb : 0 < b) (hp : 0 < p₁) :
    (isothermal g s b p₁ ρ₁ H L₀ L₁).IsHorizontal L₀ L₁ H where
  region_eq := rfl
  field_eq := fun a _ => ⟨by simp only [isothermal, stratified]; simp; positivity, by simp [isothermal, stratified],
    by simp [isothermal, stratified]⟩
  totalPressure := fun a _ a' _ h => by simp only [Plasma.totalPressure, isothermal, stratified, h]
  density := fun a _ a' _ h => by simp only [isothermal, stratified, h]
  potential := fun a _ a' _ h => by simp only [isothermal, stratified, h]

theorem carrier_eq (H : ℝ) (hH : 0 ≤ H) :
    (halfSpace L₀ L₁).carrier = (layer L₀ L₁ H ∅).carrier ∪ {a | H < a 2} := by
  ext a
  constructor
  · intro ha
    rcases le_or_gt (a 2) H with h | h
    exacts [Or.inl ⟨ha, h⟩, Or.inr h]
  · rintro (h | h)
    exacts [h.1, hH.trans (le_of_lt h)]

theorem cell_eq (H : ℝ) (hH : 0 ≤ H) : (halfSpace L₀ L₁).cell =
    (layer L₀ L₁ H ∅).cell ∪ {a | (0 ≤ a 0 ∧ a 0 < L₀) ∧ (0 ≤ a 1 ∧ a 1 < L₁) ∧ H < a 2} := by
  ext a
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases le_or_gt (a 2) H with h | h
    exacts [Or.inl ⟨h0, h1, h2, h⟩, Or.inr ⟨h0, h1, h⟩]
  · rintro (h | h)
    exacts [⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.1, h.2.1, hH.trans (le_of_lt h.2.2)⟩]

/-- A motion of a layer that does not move the points near the upper plate is a motion of the half space, after a change
of the time that makes it smooth for all times. -/
theorem isMotion_halfSpace {Y : ℝ → Space → Space} (hH : 0 < H) (hY : (layer L₀ L₁ H ∅).IsMotion Y) {H' : ℝ} (hH' : H' < H)
    (hid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Space, H' ≤ a 2 → Y t a = a) :
    (halfSpace L₀ L₁).IsMotion fun t a => Y (Real.smoothTransition t) a := by
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h2 : Continuous fun a : Space => a 2 := by fun_prop
  have near_top : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Space, H' < a 2 → Y t =ᶠ[𝓝 a] id := fun t ht a ha => by
    filter_upwards [h2.continuousAt.eventually (lt_mem_nhds ha)] with x hx using hid t ht x (le_of_lt hx)
  refine ⟨?_, fun t _ => ?_, fun a ha => ?_⟩
  · obtain ⟨U, hU, hDU, hf⟩ := hY.smooth
    have h3 : Continuous fun q : ℝ × Space => (Real.smoothTransition q.1, q.2) :=
      (Real.smoothTransition.continuous.comp continuous_fst).prodMk continuous_snd
    have h4 : ContDiff ℝ ∞ fun q : ℝ × Space => (Real.smoothTransition q.1, q.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    refine ⟨(fun q : ℝ × Space => (Real.smoothTransition q.1, q.2)) ⁻¹' U ∪ {q : ℝ × Space | H' < q.2 2},
      (hU.preimage h3).union (isOpen_lt continuous_const (h2.comp continuous_snd)), ?_, ?_⟩
    · rintro ⟨t, a⟩ ⟨-, ha⟩
      rcases lt_or_ge H' (a 2) with h | h
      · exact Or.inr h
      · exact Or.inl (hDU ⟨hσ t, ha, h.trans hH'.le⟩)
    · refine ContDiffOn.union_of_isOpen ?_ ?_ (hU.preimage h3) (isOpen_lt continuous_const (h2.comp continuous_snd))
      · exact hf.comp h4.contDiffOn fun q hq => hq
      · exact contDiff_snd.contDiffOn.congr fun q hq => hid _ (hσ _) _ (le_of_lt hq)
  · have hX := hY.isPlasmaMap _ (hσ t)
    refine ⟨?_, ?_, ?_, ?_, fun a ha => absurd ha (notMem_empty a)⟩
    · obtain ⟨U, hU, hDU, hf⟩ := hX.smooth
      refine ⟨U ∪ {a : Space | H' < a 2}, hU.union (isOpen_lt continuous_const h2), ?_, ?_⟩
      · intro a ha
        rcases lt_or_ge H' (a 2) with h | h
        · exact Or.inr h
        · exact Or.inl (hDU ⟨ha, h.trans hH'.le⟩)
      · exact ContDiffOn.union_of_isOpen hf (contDiff_id.contDiffOn.congr fun a ha => hid _ (hσ t) _ (le_of_lt ha)) hU
          (isOpen_lt continuous_const h2)
    · have h5 : ∀ a : Space, H < a 2 → Y (Real.smoothTransition t) a = a := fun a ha => hid _ (hσ t) a (hH'.trans ha).le
      rw [carrier_eq H hH.le]
      have h6 : BijOn (Y (Real.smoothTransition t)) {a : Space | H < a 2} {a | H < a 2} :=
        (bijOn_id _).congr fun a ha => (h5 a ha).symm
      refine hX.bijOn.union h6 ?_
      have h7 : Disjoint (layer L₀ L₁ H ∅).carrier {a : Space | H < a 2} :=
        Set.disjoint_left.2 fun a ha h => absurd ha.2 (not_le.2 h)
      refine (Set.injOn_union h7).2 ⟨hX.bijOn.injOn, h6.injOn, fun a ha c hc h => ?_⟩
      have h8 := (hX.bijOn.mapsTo ha).2
      rw [h, h5 c hc] at h8
      exact absurd h8 (not_le.2 hc)
    · intro a ha
      rcases lt_or_ge H' (a 2) with h | h
      · show 0 < (fderiv ℝ (Y (Real.smoothTransition t)) a).det
        rw [(near_top _ (hσ t) a h).fderiv_eq]
        simp [ContinuousLinearMap.det]
      · exact hX.det_pos a ⟨ha, h.trans hH'.le⟩
    · intro a ha p hp
      have h9 : p 2 = 0 := by
        obtain ⟨m, n, rfl⟩ := (mem_layer_periods (H := H) (held := ∅)).1 hp
        simp
      rcases lt_or_ge H' (a 2) with h | h
      · show Y (Real.smoothTransition t) (a + p) = Y (Real.smoothTransition t) a + p
        rw [hid _ (hσ t) a h.le, hid _ (hσ t) (a + p) (by simp [h9, h.le])]
      · exact hX.periodic a ⟨ha, h.trans hH'.le⟩ p hp
  · show Y (Real.smoothTransition 0) a = a
    rw [Real.smoothTransition.zero]
    rcases lt_or_ge H' (a 2) with h | h
    · exact hid 0 (by simp) a h.le
    · exact hY.start a ⟨ha, h.trans hH'.le⟩

/-- The internal energy of an ideal gas per unit volume. -/
theorem density_mul_energy (hγ : 1 < γ) (hg : g.IsIdeal γ) (hP : (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium)
    {a : Space} (ha : 0 ≤ a 2) : ρ₁ * Real.exp (-(a 2)) * g.energy (1 / (ρ₁ * Real.exp (-(a 2)))) (s (a 2)) =
      p₁ * Real.exp (-(a 2)) / (γ - 1) := by
  have h1 := Pointwise.density_mul_energy_sub (P := openAtmosphere g s b p₁ ρ₁ L₀ L₁) hγ hg hP (a := a) ha two_pos
  have hρ : 0 < ρ₁ * Real.exp (-(a 2)) := hP.density_pos a ha
  change ρ₁ * Real.exp (-(a 2)) * (g.energy (2 / (ρ₁ * Real.exp (-(a 2)))) (s (a 2)) -
    g.energy (1 / (ρ₁ * Real.exp (-(a 2)))) (s (a 2))) = p₁ * Real.exp (-(a 2)) * (2 ^ (1 - γ) - 1) / (γ - 1) at h1
  obtain ⟨k, -, he⟩ := hg
  have h2 : g.energy (2 / (ρ₁ * Real.exp (-(a 2)))) (s (a 2)) =
      2 ^ (1 - γ) * g.energy (1 / (ρ₁ * Real.exp (-(a 2)))) (s (a 2)) := by
    rw [he _ (by positivity), he _ (by positivity), div_eq_mul_one_div 2, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  rw [h2] at h1
  have h3 : (2 : ℝ) ^ (1 - γ) - 1 ≠ 0 := by
    have : (2 : ℝ) ^ (1 - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  have h4 : (γ - 1) ≠ 0 := by linarith
  field_simp at h1 ⊢
  linarith

/-- Functions of the height that fall like `exp (-z/2)` are integrable over the cell of the half space. -/
theorem integrableOn_exp : IntegrableOn (fun a : Space => Real.exp (-(a 2) / 2)) (halfSpace L₀ L₁).cell := by
  have h1 : MeasurableSet (halfSpace L₀ L₁).cell := by
    have e : (halfSpace L₀ L₁).cell = {a : Space | 0 ≤ a 0} ∩ {a | a 0 < L₀} ∩ ({a | 0 ≤ a 1} ∩ {a | a 1 < L₁}) ∩
        {a | 0 ≤ a 2} := by
      ext a; simp only [halfSpace, mem_ofPred_eq, mem_inter_iff]; tauto
    rw [e]
    have c : ∀ i : Fin 3, Measurable fun a : Space => a i := fun i => by fun_prop
    exact (((measurableSet_le measurable_const (c 0)).inter (measurableSet_lt (c 0) measurable_const)).inter
      ((measurableSet_le measurable_const (c 1)).inter (measurableSet_lt (c 1) measurable_const))).inter
      (measurableSet_le measurable_const (c 2))
  rw [← integrable_indicator_iff h1]
  let f : Fin 3 → ℝ → ℝ := ![(Ico 0 L₀).indicator fun _ => 1, (Ico 0 L₁).indicator fun _ => 1,
    (Ici 0).indicator fun z => Real.exp (-z / 2)]
  have hf : ∀ i, Integrable (f i) := by
    intro i
    fin_cases i
    · exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    · exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
    · refine (integrable_indicator_iff measurableSet_Ici).2 ((integrableOn_Ici_iff_integrableOn_Ioi).2 ?_)
      have := integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0
      refine this.congr_fun (fun z _ => ?_) measurableSet_Ioi
      simp only; congr 1; ring
  have h2 : Integrable fun x : Fin 3 → ℝ => ∏ i, f i (x i) := Integrable.fintype_prod hf
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) |>.2 h2
  refine h3.congr (Eventually.of_forall fun a => ?_)
  simp only [Function.comp, Fin.prod_univ_three]
  by_cases ha : a ∈ (halfSpace L₀ L₁).cell
  · rw [indicator_of_mem ha]
    obtain ⟨x0, x1, x2⟩ := ha
    show (Ico 0 L₀).indicator (fun _ => (1 : ℝ)) (a 0) * (Ico 0 L₁).indicator (fun _ => (1 : ℝ)) (a 1) *
      (Ici 0).indicator (fun z => Real.exp (-z / 2)) (a 2) = _
    rw [indicator_of_mem (show a 0 ∈ Ico 0 L₀ from x0), indicator_of_mem (show a 1 ∈ Ico 0 L₁ from x1),
      indicator_of_mem (show a 2 ∈ Ici 0 from x2), one_mul, one_mul]
  · rw [indicator_of_notMem ha]
    show (Ico 0 L₀).indicator (fun _ => (1 : ℝ)) (a 0) * (Ico 0 L₁).indicator (fun _ => (1 : ℝ)) (a 1) *
      (Ici 0).indicator (fun z => Real.exp (-z / 2)) (a 2) = _
    by_cases x0 : a 0 ∈ Ico 0 L₀
    · by_cases x1 : a 1 ∈ Ico 0 L₁
      · by_cases x2 : a 2 ∈ Ici 0
        · exact absurd ⟨x0, x1, x2⟩ ha
        · rw [indicator_of_notMem x2, mul_zero]
      · rw [indicator_of_notMem x1, mul_zero, zero_mul]
    · rw [indicator_of_notMem x0, zero_mul, zero_mul]

/-- The energy density of the open atmosphere at rest is integrable over a cell. -/
theorem integrableOn_energyDensity_id (hγ : 1 < γ) (hb : 0 < b) (hp : 0 < p₁) (hg : g.IsIdeal γ)
    (hP : (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium) :
    IntegrableOn ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity id) (halfSpace L₀ L₁).cell := by
  have hc : MeasurableSet (halfSpace L₀ L₁).cell := hP.region_regular.measurableSet_cell
  set A := |p₁ / (γ - 1) + b * p₁| + |ρ₁ * ((1 + b) * p₁ / ρ₁)| * 2 with hA
  have key : ∀ a ∈ (halfSpace L₀ L₁).cell, (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity id a =
      (p₁ / (γ - 1) + b * p₁ + ρ₁ * ((1 + b) * p₁ / ρ₁) * a 2) * Real.exp (-(a 2)) := by
    intro a ha
    have h1 := density_mul_energy hγ hg hP (a := a) ha.2.2
    have h2 := Isothermal.norm_field_sq (β := b) hb hp (a 2)
    have h3 : (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity id a =
        ρ₁ * Real.exp (-(a 2)) * g.energy (1 / (ρ₁ * Real.exp (-(a 2)))) (s (a 2)) +
          ρ₁ * Real.exp (-(a 2)) * ((1 + b) * p₁ / ρ₁ * a 2) +
          ‖(!₂[√(2 * b * p₁) * Real.exp (-(a 2) / 2), 0, 0] : Space)‖ ^ 2 / 2 := by
      simp [Plasma.energyDensity, openAtmosphere, isothermal, stratified, ContinuousLinearMap.det]
    rw [h3, h1, h2]; ring
  refine Integrable.mono' (g := fun a : Space => A * Real.exp (-(a 2) / 2)) (integrableOn_exp.const_mul A) ?_ ?_
  · have h4 : Continuous fun a : Space => (p₁ / (γ - 1) + b * p₁ + ρ₁ * ((1 + b) * p₁ / ρ₁) * a 2) * Real.exp (-(a 2)) := by
      fun_prop
    exact h4.aestronglyMeasurable.congr ((ae_restrict_iff' hc).2 (Eventually.of_forall fun a ha => (key a ha).symm))
  · refine (ae_restrict_iff' hc).2 (Eventually.of_forall fun a ha => ?_)
    rw [key a ha, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    have h5 : 0 ≤ a 2 := ha.2.2
    have h6 : Real.exp (-(a 2)) = Real.exp (-(a 2) / 2) * Real.exp (-(a 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h7 : a 2 * Real.exp (-(a 2) / 2) ≤ 2 := by
      have h8 : a 2 / 2 + 1 ≤ Real.exp (a 2 / 2) := Real.add_one_le_exp _
      have h9 : Real.exp (-(a 2) / 2) * Real.exp (a 2 / 2) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      nlinarith [Real.exp_pos (-(a 2) / 2)]
    have h10 : Real.exp (-(a 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc |p₁ / (γ - 1) + b * p₁ + ρ₁ * ((1 + b) * p₁ / ρ₁) * a 2| * Real.exp (-(a 2))
        ≤ (|p₁ / (γ - 1) + b * p₁| + |ρ₁ * ((1 + b) * p₁ / ρ₁)| * a 2) * Real.exp (-(a 2)) := by
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (Real.exp_pos _).le
          rw [abs_mul _ (a 2), abs_of_nonneg h5]
      _ = (|p₁ / (γ - 1) + b * p₁| * Real.exp (-(a 2) / 2) + |ρ₁ * ((1 + b) * p₁ / ρ₁)| * (a 2 * Real.exp (-(a 2) / 2))) *
            Real.exp (-(a 2) / 2) := by rw [h6]; ring
      _ ≤ A * Real.exp (-(a 2) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [hA]
          gcongr
          exact mul_le_of_le_one_right (abs_nonneg _) h10

end Drain

open Drain in
/-- **Proposition 7**, the states of lower energy. Let an ideal gas with `γ > 1` be in equilibrium in the atmosphere without an
upper plate, for `b`, `p₁`, `ρ₁`, `L₁ > 0`. Let `c₀ > c_*` be the zero of `F` and `L_* = 𝓛(c₀)`. If the period `L₀` of the field
lines is larger than `L_*`, there is a motion of the atmosphere that does not move the points above some height and leads to
a state of lower energy. The paper starts from a line more than `log (1 + b)/(γ - 1)` above the plate. The atmosphere
contains lines at every height, so the statement does not name this condition. -/
theorem openAtmosphere_exists_lower {g : Gas} {s : ℝ → ℝ} {γ b p₁ ρ₁ c₀ L₀ L₁ : ℝ} (hγ : 1 < γ) (hb : 0 < b)
    (hp : 0 < p₁) (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hc : drainThreshold γ b < c₀) (h0 : drainEnergy γ b c₀ = 0)
    (hL : drainLength γ b c₀ < L₀) (hL₁ : 0 < L₁) (hP : (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium) :
    ∃ Y, (openAtmosphere g s b p₁ ρ₁ L₀ L₁).region.IsMotion Y ∧ IsIdentityAbove Y ∧
      (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy (Y 1) < (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy id := by
  have h₀ : 0 < L₀ := by
    refine lt_of_le_of_lt ?_ hL
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun Z hZ => ?_)
    have h1 := ((drain_functions hγ hb).1 c₀ hc).2.1 Z hZ
    exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (le_max_left _ _) _) _) (Real.rpow_nonneg h1.le _)
  obtain ⟨c, hc', hLc, hneg⟩ := exists_drain hγ hb hc h0 hL
  obtain ⟨H, hH, hnl⟩ := isothermal_not_lineStable (s := s) hγ hb hp hρ hg hc' hneg hL₁
    fun H hH => by rw [hLc]; exact isEquilibrium_layer h₀ hL₁ hH hP
  rw [hLc] at hnl
  have hPH := isEquilibrium_layer h₀ hL₁ hH hP
  obtain ⟨Y, hY, ⟨H', hH', hid⟩, hlow⟩ := exists_lower_motion_top h₀ hL₁ hH hPH (isHorizontal_layer hb hp) hnl
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨fun t a => Y (Real.smoothTransition t) a, isMotion_halfSpace hH hY hH' hid,
    ⟨H', fun t _ a ha => hid _ (hσ t) a ha⟩, ?_⟩
  have h1 : (fun a => Y (Real.smoothTransition 1) a) = Y 1 := by rw [Real.smoothTransition.one]
  show (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy (fun a => Y (Real.smoothTransition 1) a) < _
  rw [h1]
  -- the energies over the layer and above it
  set top : Set Space := {a | (0 ≤ a 0 ∧ a 0 < L₀) ∧ (0 ≤ a 1 ∧ a 1 < L₁) ∧ H < a 2} with htop
  have hcell : (halfSpace L₀ L₁).cell = (layer L₀ L₁ H ∅).cell ∪ top := cell_eq H hH.le
  have hdis : Disjoint (layer L₀ L₁ H ∅).cell top :=
    Set.disjoint_left.2 fun a ha h => absurd ha.2.2.2 (not_le.2 h.2.2)
  have hmtop : MeasurableSet top := by
    have e : top = (halfSpace L₀ L₁).cell \ (layer L₀ L₁ H ∅).cell := by
      rw [hcell, union_sdiff_left, hdis.symm.sdiff_eq_left]
    rw [e]
    exact hP.region_regular.measurableSet_cell.diff hPH.region_regular.measurableSet_cell
  have hint := integrableOn_energyDensity_id hγ hb hp hg hP
  have hsplit : ∀ X : Space → Space, IntegrableOn ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity X)
      (layer L₀ L₁ H ∅).cell → IntegrableOn ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity X) top →
      (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy X = (isothermal g s b p₁ ρ₁ H L₀ L₁).energy X +
        ∫ a in top, (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity X a := fun X h2 h3 => by
    show ∫ a in (halfSpace L₀ L₁).cell, _ = _
    rw [hcell, setIntegral_union hdis hmtop h2 h3]
    rfl
  have hbd : Bornology.IsBounded (isothermal g s b p₁ ρ₁ H L₀ L₁).region.cell := isBounded_layer_cell
  have hlayer : ∀ X, (layer L₀ L₁ H ∅).IsPlasmaMap X →
      IntegrableOn ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity X) (layer L₀ L₁ H ∅).cell := fun X hX =>
    hPH.region_regular.integrableOn_cell hbd (hPH.continuousOn_energyDensity hX)
  have heq : EqOn ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity (Y 1))
      ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity id) top := by
    intro a ha
    have h2 : Continuous fun a : Space => a 2 := by fun_prop
    have h3 : Y 1 =ᶠ[𝓝 a] id := by
      filter_upwards [h2.continuousAt.eventually (lt_mem_nhds (hH'.trans ha.2.2))] with x hx using
        hid 1 (by simp) x (le_of_lt hx)
    simp only [Plasma.energyDensity, h3.fderiv_eq, h3.eq_of_nhds]
  have hidtop : IntegrableOn ((openAtmosphere g s b p₁ ρ₁ L₀ L₁).energyDensity id) top :=
    hint.mono_set (hcell ▸ subset_union_right)
  rw [hsplit (Y 1) (hlayer _ (hY.isPlasmaMap 1 (by simp))) (hidtop.congr_fun heq.symm hmtop),
    hsplit id (hlayer _ (Region.isPlasmaMap_id _)) hidtop, setIntegral_congr_fun hmtop heq]
  linarith

/-- **Proposition 7**, last sentence: for every `γ > 1` and `b > 0` there is a length such that for every longer period `L₀`
of the field lines a motion leads from the atmosphere of the theorem above, in equilibrium with an ideal gas, to a state of
lower energy. The length depends on `γ` and `b` only. The motion does not move the points above some height. -/
theorem openAtmosphere_long_lines {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b) : ∃ Lmin > 0, ∀ L₀ > Lmin, ∀ L₁ > 0,
    ∀ (g : Gas) (s : ℝ → ℝ), ∀ p₁ > 0, ∀ ρ₁ > 0, g.IsIdeal γ → (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium →
    ∃ Y, (openAtmosphere g s b p₁ ρ₁ L₀ L₁).region.IsMotion Y ∧ IsIdentityAbove Y ∧
      (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy (Y 1) < (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy id := by
  obtain ⟨-, -, -, c₀, ⟨hc, h0⟩, -⟩ := drain_functions hγ hb
  refine ⟨max (drainLength γ b c₀) 1, lt_max_of_lt_right one_pos, fun L₀ hL L₁ hL₁ g s p₁ hp ρ₁ hρ hg hP => ?_⟩
  exact openAtmosphere_exists_lower hγ hb hp hρ hg hc h0 ((le_max_left _ _).trans_lt hL) hL₁ hP

end PlasmaEnergy
