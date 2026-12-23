-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Layer

public section

/-!
# The definitions are not empty

An ideal gas that satisfies all conditions, the layer of Propositions 8 and 10 as an equilibrium, an admissible
map of it that is not the identity, and its vertical field lines.
-/

open scoped ContDiff Gradient
open MeasureTheory Set

namespace PlasmaEnergy

/-- The ideal gas with `p = exp(s) ρ^γ`. -/
@[expose] noncomputable def idealGas (γ : ℝ) : Gas := ⟨fun V s => Real.exp s * V ^ (1 - γ) / (γ - 1)⟩

theorem idealGas_isIdeal (γ : ℝ) : (idealGas γ).IsIdeal γ := ⟨Real.exp, Real.exp_pos, fun _ _ _ => rfl⟩

private theorem idealGas_hasDerivAt {γ : ℝ} (hγ : 1 < γ) {V : ℝ} (hV : 0 < V) (s : ℝ) :
    HasDerivAt (fun V' => (idealGas γ).energy V' s) (-(Real.exp s * V ^ (-γ))) V := by
  refine (((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hV.ne')).const_mul (Real.exp s)).div_const
    (γ - 1)).congr_deriv ?_
  have h : γ - 1 ≠ 0 := by linarith
  rw [show 1 - γ - 1 = -γ by ring]
  field_simp
  ring

theorem idealGas_pressure {γ : ℝ} (hγ : 1 < γ) {V : ℝ} (hV : 0 < V) (s : ℝ) :
    (idealGas γ).pressure V s = Real.exp s * V ^ (-γ) := by
  rw [Gas.pressure, (idealGas_hasDerivAt hγ hV s).deriv, neg_neg]

theorem idealGas_isRegular {γ : ℝ} (hγ : 1 < γ) : (idealGas γ).IsRegular where
  contDiffOn := by
    intro q hq
    have hq' : q.1 ≠ 0 := (mem_Ioi.1 hq.1).ne'
    have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1 ^ (1 - γ)) q :=
      contDiffAt_fst.rpow_const_of_ne hq'
    exact (((Real.contDiff_exp.contDiffAt.comp q contDiffAt_snd).mul h1).div_const _).contDiffWithinAt
  pressure_pos := by
    intro V hV s
    rw [idealGas_pressure hγ hV]
    have := Real.rpow_pos_of_pos hV (-γ)
    positivity
  convexOn := by
    intro s
    have hd : ∀ V ∈ Ioi (0 : ℝ), HasDerivAt (fun V' => (idealGas γ).energy V' s) (-(Real.exp s * V ^ (-γ))) V :=
      fun V hV => idealGas_hasDerivAt hγ hV s
    refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
      (fun V hV => (hd V hV).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun V hV => (hd V hV).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro V hV W hW hVW
      rw [(hd V hV).deriv, (hd W hW).deriv, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hV hVW (by linarith)) (Real.exp_pos s).le

/-- The entropy of the layer for the gas `idealGas (5/3)`. -/
@[expose] noncomputable def layerEntropy (a : Space) : ℝ := Real.log (21 - 20 * a 2)

/-- The layer of Propositions 8 and 10 is an equilibrium, for every field strength and all periods. -/
theorem convectionLayer_isEquilibrium (B : ℝ) {L₀ L₁ : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) :
    (convectionLayer (idealGas (5 / 3)) layerEntropy B L₀ L₁).IsEquilibrium := by
  have hpos : ∀ a ∈ (layer L₀ L₁ 1 (plates 1)).carrier, 0 < 21 - 20 * a 2 := fun a ha => by
    have := (mem_layer_carrier.1 ha).2; linarith
  refine ⟨⟨layer_plates_isRegular h₀ h₁ one_pos, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => one_pos, ?_, ?_, ?_⟩,
    idealGas_isRegular (by norm_num), hpos, ?_⟩
  · exact contDiff_const.smoothUpTo _
  · refine ContDiff.smoothUpTo ?_ _; simp only [convectionLayer]; fun_prop
  · exact contDiff_const.smoothUpTo _
  · refine ⟨{a | 0 < 21 - 20 * a 2}, isOpen_lt continuous_const (by fun_prop), hpos, fun a ha => ?_⟩
    have h1 : ContDiffAt ℝ ∞ (fun a : Space => 21 - 20 * a 2) a := by fun_prop
    exact (h1.log (ne_of_gt ha)).contDiffWithinAt
  · refine ContDiff.smoothUpTo ?_ _; simp only [convectionLayer]; fun_prop
  · intro a _ p hp
    obtain ⟨m, n, rfl⟩ := mem_layer_periods.1 hp
    simp [convectionLayer, layerEntropy]
  · intro a _
    simp [convectionLayer]
  · intro a _
    have h1 : (convectionLayer (idealGas (5 / 3)) layerEntropy B L₀ L₁).totalPressure
        = fun a => (21 + ‖(!₂[0, 0, B] : Space)‖ ^ 2 / 2) - 20 * a 2 := by
      funext a; simp only [Plasma.totalPressure, convectionLayer]; ring
    rw [h1]
    simp only [convectionLayer, gradient, fderiv_const_sub, map_neg, one_smul]
    simp
  · intro a ha
    have h1 := frontier_layer (L₀ := L₀) (L₁ := L₁) (held := plates 1) one_pos
    exact absurd (h1 ▸ ha.1 : a ∈ plates 1) ha.2
  · intro a ha
    simp only [convectionLayer, div_one]
    rw [idealGas_pressure (by norm_num) one_pos, layerEntropy, Real.exp_log (hpos a ha), Real.one_rpow, mul_one]

/-! ## An admissible map that is not the identity -/

/-- A horizontal shear: the plasma at height `z` moves by `t z (1 - z)` along the first axis. -/
@[expose] noncomputable def shear (t : ℝ) (a : Space) : Space :=
  a + (t * (a 2 * (1 - a 2))) • EuclideanSpace.single 0 1

private theorem shear_height (t : ℝ) (a : Space) : shear t a 2 = a 2 := by simp [shear]

private theorem shear_neg_shear (t : ℝ) (a : Space) : shear (-t) (shear t a) = a := by
  rw [shear, shear_height, shear, add_assoc, ← add_smul]; simp

private theorem shear_det (t : ℝ) (a : Space) : (fderiv ℝ (shear t) a).det = 1 := by
  have h2 : HasFDerivAt (fun a : Space => a 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasFDerivAt_id a).add (((h2.mul (h2.const_sub 1)).const_mul t).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  have h3 : HasFDerivAt (shear t) _ a := h1
  rw [h3.fderiv]
  have h4 := LinearMap.transvection.det (R := ℝ) (V := Space)
    ((t * (1 - 2 * a 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  rw [ContinuousLinearMap.det]
  convert h4 using 2
  · ext v i
    simp [LinearMap.transvection.apply]
    ring_nf
  · simp

theorem shear_isPlasmaMap (L₀ L₁ t : ℝ) : (layer L₀ L₁ 1 (plates 1)).IsPlasmaMap (shear t) where
  smooth := ContDiff.smoothUpTo (by unfold shear; fun_prop) _
  bijOn := by
    have h : ∀ r, MapsTo (shear r) (layer L₀ L₁ 1 (plates 1)).carrier (layer L₀ L₁ 1 (plates 1)).carrier :=
      fun r a ha => by rw [mem_layer_carrier, shear_height]; exact ha
    refine InvOn.bijOn (f' := shear (-t)) ⟨fun a _ => shear_neg_shear t a, fun a _ => ?_⟩ (h t) (h (-t))
    simpa using shear_neg_shear (-t) a
  det_pos := fun a _ => by rw [shear_det]; exact one_pos
  periodic := by
    intro a _ p hp
    obtain ⟨m, n, rfl⟩ := mem_layer_periods.1 hp
    simp only [shear]
    simp
    abel
  held := by
    intro a ha
    have : a 2 * (1 - a 2) = 0 := by rcases ha with h | h <;> simp [h]
    simp [shear, this]

/-- The shear is admissible. -/
theorem shear_isAdmissible (L₀ L₁ : ℝ) : (layer L₀ L₁ 1 (plates 1)).IsAdmissible (shear 1) := by
  refine ⟨shear_isPlasmaMap L₀ L₁ 1, shear, ⟨ContDiff.smoothUpTo ?_ _, fun t _ => shear_isPlasmaMap L₀ L₁ t, fun a _ => ?_⟩,
    fun a _ => rfl⟩
  · unfold shear; fun_prop
  · simp [shear]

/-- The shear moves the points at half height. -/
theorem shear_ne_self {a : Space} (ha : a 2 = 1 / 2) : shear 1 a ≠ a := by
  intro h
  have := congrArg (fun x : Space => x 0) h
  simp [shear, ha] at this
  norm_num at this

/-! ## The field lines of the layer -/

/-- Every point of the layer lies on a vertical field line that runs from plate to plate in the time `1/B`. -/
theorem convectionLayer_linesClose (g : Gas) (s : Space → ℝ) {B : ℝ} (hB : 0 < B) (L₀ L₁ : ℝ) :
    (convectionLayer g s B L₀ L₁).LinesClose := by
  have hm : MeasurableSet (layer L₀ L₁ 1 (plates 1)).carrier :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun a : Space => a 2)).measurableSet
  refine (ae_restrict_mem hm).mono fun a ha => ?_
  rw [mem_layer_carrier] at ha
  let c : ℝ → Space := fun t => !₂[a 0, a 1, 0] + t • !₂[0, 0, B]
  have hc : ∀ t, c t 2 = t * B := fun t => by simp [c]
  have hT : ∀ t ∈ Icc 0 (1 / B), 0 ≤ t * B ∧ t * B ≤ 1 := fun t ht =>
    ⟨mul_nonneg ht.1 hB.le, (le_div_iff₀ hB).1 ht.2⟩
  refine ⟨c, 1 / B, ⟨by positivity, fun t ht => ?_, fun t _ => ?_, fun t ht h => ?_, Or.inl ⟨?_, ?_⟩⟩, a 2 / B,
    ⟨by have := ha.1; positivity, by gcongr; exact ha.2⟩, ?_⟩
  · show 0 ≤ c t 2 ∧ c t 2 ≤ 1
    rw [hc]; exact hT t ht
  · have h1 : HasDerivAt c ((1 : ℝ) • (!₂[0, 0, B] : Space)) t :=
      ((hasDerivAt_id t).smul_const (!₂[0, 0, B] : Space)).const_add _
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  · have h1 : c t 2 = 0 ∨ c t 2 = 1 := h
    rw [hc] at h1
    have h2 := mul_pos ht.1 hB
    have h3 := (lt_div_iff₀ hB).1 ht.2
    rcases h1 with h1 | h1 <;> linarith
  · exact Or.inl (by rw [hc]; simp)
  · exact Or.inr (by rw [hc]; field_simp)
  · ext i
    fin_cases i <;> simp [c]
    field_simp

end PlasmaEnergy
