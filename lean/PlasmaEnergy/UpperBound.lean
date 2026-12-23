-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Calibration
public import PlasmaEnergy.Layer

public section

/-!
# Proposition 10: a layer that is stable at every amplitude

The argument of Lemma 9, for the layer of Proposition 8 and the function `S = s (z - Z) + Δ² K`. The derivative of
`S(z, X₃)` along the vertical lines has the integral zero over a cell, and together with the integrand of
Lemma 1 it is non-negative at every point.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

open Certificate

/-- The pressure of an ideal gas is `k(s) V^(-γ)`; at `V = 1` it is `k(s)`. -/
theorem Gas.pressure_one {g : Gas} {γ : ℝ} (hγ : γ ≠ 1) {k : ℝ → ℝ}
    (hk : ∀ V > 0, ∀ s, g.energy V s = k s * V ^ (1 - γ) / (γ - 1)) (s : ℝ) : g.pressure 1 s = k s := by
  have h1 : HasDerivAt (fun V : ℝ => k s * V ^ (1 - γ) / (γ - 1))
      (k s * ((1 - γ) * (1 : ℝ) ^ (1 - γ - 1)) / (γ - 1)) 1 :=
    ((Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul _).div_const _
  have h2 : (fun V => g.energy V s) =ᶠ[nhds 1] fun V : ℝ => k s * V ^ (1 - γ) / (γ - 1) := by
    filter_upwards [lt_mem_nhds one_pos] with V hV using hk V hV s
  have h3 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [Gas.pressure, h2.deriv_eq, h1.deriv, Real.one_rpow]
  field_simp
  ring

/-- The function `S(z, Z)` of the proof of Proposition 10. -/
private noncomputable def calib (s z Z : ℝ) : ℝ := s * (z - Z) + (Z - z) ^ 2 * K (1 - z) (1 - Z)

private theorem hasDerivAt_calib (s : ℝ) {z Z : ℝ → ℝ} {v t : ℝ} (hz : HasDerivAt z 1 t) (hZ : HasDerivAt Z v t) :
    HasDerivAt (fun r => calib s (z r) (Z r))
      (s - 2 * (Z t - z t) * K (1 - z t) (1 - Z t) + (Z t - z t) ^ 2 * Kz (1 - z t) (1 - Z t)
        + v * (-s + (Z t - z t) * (2 * K (1 - z t) (1 - Z t) + (Z t - z t) * KZ (1 - z t) (1 - Z t)))) t := by
  have hy : HasDerivAt (fun r => 1 - z r) (-1) t := hz.const_sub 1
  have hY : HasDerivAt (fun r => 1 - Z r) (-v) t := hZ.const_sub 1
  have hK : HasDerivAt (fun r => K (1 - z r) (1 - Z r))
      (Kz (1 - z t) (1 - Z t) + v * KZ (1 - z t) (1 - Z t)) t := by
    unfold K
    refine (((((((((hY.const_mul 12).const_sub 10).add ((hY.pow 2).const_mul 12)).sub
      ((hY.pow 3).const_mul 5)).sub (hy.const_mul 20)).add ((hy.const_mul 18).mul hY)).sub
      ((hy.const_mul 5).mul (hY.pow 2))).add ((hy.pow 2).const_mul 15)).sub
      (((hy.pow 2).const_mul 14).mul hY)).sub ((hy.pow 3).const_mul 6) |>.congr_deriv ?_
    simp only [Kz, KZ, Pi.pow_apply]
    norm_num
    ring
  refine (((hz.sub hZ).const_mul s).add (((hZ.sub hz).pow 2).mul hK)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.pow_apply]
  norm_num
  ring

private theorem contDiff_calib (s : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => calib s q.1 q.2 := by
  unfold calib K; fun_prop

private theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F} {a : Space}
    (hf : DifferentiableAt ℝ f a) (e : Space) : HasDerivAt (fun t : ℝ => f (a + t • e)) (fderiv ℝ f a e) 0 := by
  have hl : HasDerivAt (fun t : ℝ => a + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add a
  have h0 : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  exact h0.comp_hasDerivAt 0 hl

/-- The inequality of Proposition 10. The layer of Proposition 8 (density `1`, pressure `21 - 20 z`, gravity `20`, height `1`,
an ideal gas with `γ = 5/3`, a uniform vertical field `B` held by both plates, any horizontal periods) is an
absolute minimum of the potential energy among all admissible maps if `B² ≥ 13/2`. -/
theorem convectionLayer_energy_le {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁)
    (hs : ∀ a ∈ (convectionLayer g s B L₀ L₁).region.carrier, 21 - 20 * a 2 = g.pressure 1 (s a))
    (hB : 13 / 2 ≤ B ^ 2) {X : Space → Space} (hX : (convectionLayer g s B L₀ L₁).region.IsAdmissible X) :
    (convectionLayer g s B L₀ L₁).energy id ≤ (convectionLayer g s B L₀ L₁).energy X := by
  obtain ⟨k, -, hk⟩ := hg
  have hG : (layer L₀ L₁ 1 (plates 1)).IsRegular := layer_plates_isRegular h₀ h₁ one_pos
  set D := (layer L₀ L₁ 1 (plates 1)).carrier with hD
  have hXm : (layer L₀ L₁ 1 (plates 1)).IsPlasmaMap X := hX.1
  have hk' : ∀ a ∈ D, k (s a) = 21 - 20 * a 2 := fun a ha => by
    rw [hs a ha, Gas.pressure_one (by norm_num) hk]
  have hrange : ∀ a ∈ D, 0 ≤ X a 2 ∧ X a 2 ≤ 1 := fun a ha => hXm.bijOn.mapsTo ha
  let e₂ : Space := EuclideanSpace.single 2 1
  have he : (!₂[0, 0, B] : Space) = B • e₂ := by ext i; fin_cases i <;> simp [e₂]
  -- the energy densities on the layer
  have hdens : ∀ Y : Space → Space, (∀ a ∈ D, 0 < (fderiv ℝ Y a).det) → ∀ a ∈ D,
      (convectionLayer g s B L₀ L₁).energyDensity Y a
        = 3 / 2 * (21 - 20 * a 2) * (fderiv ℝ Y a).det ^ (1 - 5 / 3 : ℝ) + 20 * Y a 2
          + B ^ 2 * ‖fderiv ℝ Y a e₂‖ ^ 2 / (2 * (fderiv ℝ Y a).det) := by
    intro Y hY a ha
    simp only [Plasma.energyDensity, convectionLayer, div_one, one_mul]
    rw [hk _ (hY a ha), hk' a ha, he, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hid : ∀ a ∈ D, (convectionLayer g s B L₀ L₁).energyDensity id a
      = 3 / 2 * (21 - 20 * a 2) + 20 * a 2 + B ^ 2 / 2 := by
    intro a ha
    have h1 : (fderiv ℝ (id : Space → Space) a).det = 1 := by simp [ContinuousLinearMap.det]
    rw [hdens id (fun a _ => by simp [ContinuousLinearMap.det]) a ha, h1]
    simp [e₂]
  -- continuity on the closed layer
  have cX : ContinuousOn X D := fun a ha => (hXm.smooth.contDiffAt ha).continuousAt.continuousWithinAt
  have cX' : ContinuousOn (fderiv ℝ X) D := fun a ha =>
    ((hXm.smooth.contDiffAt ha).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have cJ : ContinuousOn (fun a => (fderiv ℝ X a).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn cX'
  have cz : ContinuousOn (fun a : Space => a 2) D := by fun_prop
  have cZ : ContinuousOn (fun a => X a 2) D :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn cX
  have cE : ContinuousOn (fun a => 3 / 2 * (21 - 20 * a 2) * (fderiv ℝ X a).det ^ (1 - 5 / 3 : ℝ) + 20 * X a 2
      + B ^ 2 * ‖fderiv ℝ X a e₂‖ ^ 2 / (2 * (fderiv ℝ X a).det)) D := by
    refine ((((continuousOn_const.sub (continuousOn_const.mul cz)).const_mul _).mul
      (cJ.rpow_const fun a ha => Or.inl (hXm.det_pos a ha).ne')).add (continuousOn_const.mul cZ)).add ?_
    exact (continuousOn_const.mul ((cX'.clm_apply continuousOn_const).norm.pow 2)).div
      (continuousOn_const.mul cJ) fun a ha => (mul_pos two_pos (hXm.det_pos a ha)).ne'
  have cE0 : ContinuousOn (fun a : Space => 3 / 2 * (21 - 20 * a 2) + 20 * a 2 + B ^ 2 / 2) D := by fun_prop
  -- the function `S(z, X₃)` and its vertical derivative
  let h : Space → ℝ := fun a => calib (B ^ 2) (a 2) (X a 2)
  have hh : ∀ a ∈ D, ContDiffAt ℝ 1 h a := by
    intro a ha
    have h1 : ContDiffAt ℝ ∞ (fun a : Space => a 2) a := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun a : Space => X a 2) a :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp a (hXm.smooth.contDiffAt ha)
    exact ((contDiff_calib (B ^ 2)).contDiffAt.comp a (h1.prodMk h2)).of_le (by simp)
  have hh' : ∀ a ∈ D, fderiv ℝ h a e₂ = B ^ 2 - 2 * (X a 2 - a 2) * K (1 - a 2) (1 - X a 2)
      + (X a 2 - a 2) ^ 2 * Kz (1 - a 2) (1 - X a 2) + fderiv ℝ X a e₂ 2 * (-B ^ 2 + (X a 2 - a 2)
        * (2 * K (1 - a 2) (1 - X a 2) + (X a 2 - a 2) * KZ (1 - a 2) (1 - X a 2))) := by
    intro a ha
    have h0 : a + (0 : ℝ) • e₂ = a := by simp
    have h1 := hasDerivAt_line ((hh a ha).differentiableAt (by simp)) e₂
    have h2 : HasDerivAt (fun t : ℝ => (a + t • e₂) 2) 1 0 := by
      have h4 : (fun t : ℝ => (a + t • e₂) 2) = fun t => a 2 + t := by funext t; simp [e₂]
      rw [h4]; exact (hasDerivAt_id 0).const_add _
    have h3 : HasDerivAt (fun t : ℝ => X (a + t • e₂) 2) (fderiv ℝ X a e₂ 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_line ((hXm.smooth.contDiffAt ha).differentiableAt (by simp)) e₂)
    have h5 := hasDerivAt_calib (B ^ 2) h2 h3
    simp only [h0] at h5
    exact h1.unique h5
  have cS : ContinuousOn (fun a => fderiv ℝ h a e₂) D := fun a ha =>
    (((hh a ha).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have iS : ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, fderiv ℝ h a e₂ = 0 := by
    refine integral_partial_eq_zero h₀.le h₁.le zero_le_one 2 hh fun a ha h0 => ?_
    have hp : ∀ b ∈ plates 1, h b = 0 := fun b hb => by
      have : X b = b := hXm.held b hb
      simp [h, this, calib]
    rw [hp a (Or.inl h0), hp _ (Or.inr (by simp [h0]))]
  -- the total pressure
  have iP := integral_comp_mul_det hG hXm (f := fun a : Space => 21 - 20 * a 2 + B ^ 2 / 2) (by
    intro a _ p hp
    obtain ⟨m, n, rfl⟩ := mem_layer_periods.1 hp
    simp)
  have cP : ContinuousOn (fun a => (21 - 20 * X a 2 + B ^ 2 / 2) * (fderiv ℝ X a).det) D :=
    ((continuousOn_const.sub (continuousOn_const.mul cZ)).add continuousOn_const).mul cJ
  have cP0 : ContinuousOn (fun a : Space => 21 - 20 * a 2 + B ^ 2 / 2) D := by fun_prop
  -- the sum of the three integrals
  have hX1 : (convectionLayer g s B L₀ L₁).energy X = ∫ a in (layer L₀ L₁ 1 (plates 1)).cell,
      (3 / 2 * (21 - 20 * a 2) * (fderiv ℝ X a).det ^ (1 - 5 / 3 : ℝ) + 20 * X a 2
        + B ^ 2 * ‖fderiv ℝ X a e₂‖ ^ 2 / (2 * (fderiv ℝ X a).det)) :=
    setIntegral_congr_fun hG.measurableSet_cell fun a ha =>
      hdens X hXm.det_pos a (hG.cell_subset ha)
  have hX0 : (convectionLayer g s B L₀ L₁).energy id = ∫ a in (layer L₀ L₁ 1 (plates 1)).cell,
      (3 / 2 * (21 - 20 * a 2) + 20 * a 2 + B ^ 2 / 2) :=
    setIntegral_congr_fun hG.measurableSet_cell fun a ha => hid a (hG.cell_subset ha)
  rw [hX1, hX0, ← sub_nonneg]
  have i1 := integrableOn_cell (held := plates 1) cE
  have i2 := integrableOn_cell (held := plates 1) cE0
  have i3 := integrableOn_cell (held := plates 1) cP
  have i4 := integrableOn_cell (held := plates 1) cP0
  have i5 := integrableOn_cell (held := plates 1) cS
  have total := integral_add ((i1.sub i2).add (i3.sub i4)) i5
  rw [integral_add' (i1.sub i2) (i3.sub i4), integral_sub' i1 i2, integral_sub' i3 i4, iP, sub_self, add_zero, iS,
    add_zero] at total
  rw [← total]
  refine setIntegral_nonneg hG.measurableSet_cell fun a ha => ?_
  have haD := hG.cell_subset ha
  have hJ := hXm.det_pos a haD
  have hz : 0 ≤ a 2 ∧ a 2 ≤ 1 := haD
  have hZ := hrange a haD
  have main := calibration (y := 1 - a 2) (Y := 1 - X a 2) (v := fderiv ℝ X a e₂ 2) (by linarith) (by linarith)
    (by linarith) (by linarith) hJ hB
  have hv : (fderiv ℝ X a e₂ 2) ^ 2 ≤ ‖fderiv ℝ X a e₂‖ ^ 2 := by
    rw [← sq_abs (fderiv ℝ X a e₂ 2), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2
  have hv' : B ^ 2 / 2 * ((fderiv ℝ X a e₂ 2) ^ 2 / (fderiv ℝ X a).det)
      ≤ B ^ 2 * ‖fderiv ℝ X a e₂‖ ^ 2 / (2 * (fderiv ℝ X a).det) := by
    rw [mul_div_mul_comm]
    gcongr
  simp only [Pi.add_apply, Pi.sub_apply, hh' a haD]
  have e1 : 1 - a 2 - (1 - X a 2) = X a 2 - a 2 := by ring
  rw [e1] at main
  linarith

/-- **Proposition 10.** The layer of Proposition 8, in equilibrium with an ideal gas, `γ = 5/3`, is an absolute minimum of the
potential energy if `B² ≥ 13/2`, for all horizontal periods. The entropy `s` is any function for which the layer is an
equilibrium. -/
theorem convectionLayer_isMinimum {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB : 13 / 2 ≤ B ^ 2) :
    (convectionLayer g s B L₀ L₁).IsMinimum := fun _ hX =>
  convectionLayer_energy_le hg h₀ h₁ (fun a ha => by simpa [convectionLayer] using hP.state a ha) hB hX

end PlasmaEnergy
