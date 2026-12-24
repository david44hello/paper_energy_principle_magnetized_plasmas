-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FieldDerivative
public import PlasmaEnergy.Enthalpy

public section

/-!
# Theorem 11: a test on pairs of points
-/

open scoped ContDiff Gradient
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma}

namespace Pointwise

variable {P : Plasma}

/-! ## A bounded region has no periods -/

/-- The only period of a bounded region that is not empty is zero. -/
theorem period_eq_zero {G : Region} (hG : G.IsRegular) (hb : Bornology.IsBounded G.carrier) {a p : Space}
    (ha : a ∈ G.carrier) (hp : p ∈ G.periods) : p = 0 := by
  by_contra hne
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖a‖) / ‖p‖)
  have h2 := hM _ (hG.add_mem a ha _ (nsmul_mem hp n))
  have h3 : (n : ℝ) * ‖p‖ ≤ ‖a + n • p‖ + ‖a‖ := by
    calc (n : ℝ) * ‖p‖ = ‖n • p‖ := by rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      _ = ‖(a + n • p) - a‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  rw [div_lt_iff₀ (norm_pos_iff.2 hne)] at hn
  linarith

/-- The cell of a bounded region is the region itself. -/
theorem cell_eq_carrier {G : Region} (hG : G.IsRegular) (hb : Bornology.IsBounded G.carrier) :
    G.cell = G.carrier := by
  refine subset_antisymm hG.cell_subset fun a ha => ?_
  obtain ⟨p, ⟨hp, hap⟩, -⟩ := hG.existsUnique_cell a ha
  rwa [period_eq_zero hG hb ha hp, add_zero] at hap

/-! ## Smoothness and gradients -/

theorem smoothUpTo_inner {D : Set Space} {f g : Space → Space} (hf : SmoothUpTo D f) (hg : SmoothUpTo D g) :
    SmoothUpTo D fun a => inner ℝ (f a) (g a) := by
  obtain ⟨U, hU, hDU, hf⟩ := hf
  obtain ⟨V, hV, hDV, hg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hDU hDV,
    (hf.mono inter_subset_left).inner ℝ (hg.mono inter_subset_right)⟩

theorem smoothUpTo_sub_id {D : Set Space} {f : Space → Space} (hf : SmoothUpTo D f) :
    SmoothUpTo D fun a => f a - a := by
  obtain ⟨U, hU, hDU, hf⟩ := hf
  exact ⟨U, hU, hDU, hf.sub contDiffOn_id⟩

theorem smoothUpTo_totalPressure (hP : P.IsBalanced) : SmoothUpTo P.region.carrier P.totalPressure := by
  obtain ⟨U, hU, hDU, hf⟩ := hP.smooth_pressure
  obtain ⟨V, hV, hDV, hg⟩ := hP.smooth_field
  exact ⟨U ∩ V, hU.inter hV, subset_inter hDU hDV,
    (hf.mono inter_subset_left).add (((hg.mono inter_subset_right).norm_sq ℝ).div_const 2)⟩

theorem continuousOn_gradient {D : Set Space} {f : Space → ℝ} (hf : SmoothUpTo D f) :
    ContinuousOn (fun a => ∇ f a) D :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn hf.continuousOn_fderiv

/-- The gradient of an affine potential is constant, also at the walls. -/
theorem gradient_potential (hP : P.IsBalanced) {g : Space} {m : ℝ}
    (h : ∀ a ∈ P.region.carrier, P.potential a = inner ℝ g a + m) :
    ∀ a ∈ P.region.carrier, ∇ P.potential a = g := by
  have h1 : EqOn (fun a => ∇ P.potential a) (fun _ => g) (interior P.region.carrier) := by
    intro a ha
    have h2 : P.potential =ᶠ[nhds a] fun a => inner ℝ g a + m := by
      filter_upwards [isOpen_interior.mem_nhds ha] with b hb using h b (interior_subset hb)
    have h3 : HasGradientAt (fun a => inner ℝ g a + m) g a := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((InnerProductSpace.toDual ℝ Space g).hasFDerivAt).add_const m
    exact h2.gradient_eq.trans h3.gradient
  exact h1.of_subset_closure (continuousOn_gradient hP.smooth_potential) continuousOn_const interior_subset
    hP.region_regular.closure_interior.ge

/-- In uniform gravity the work against gravity follows from the balance of forces. -/
theorem density_mul_potential_sub (hP : P.IsBalanced) (hu : P.UniformGravity) {a x : Space}
    (ha : a ∈ P.region.carrier) (hx : x ∈ P.region.carrier) :
    P.density a * (P.potential x - P.potential a) =
      inner ℝ (x - a) (fderiv ℝ P.field a (P.field a)) - inner ℝ (x - a) (∇ P.totalPressure a) := by
  obtain ⟨g, m, hg⟩ := hu
  have h1 := congrArg (fun v : Space => inner ℝ (x - a) v) (hP.force_balance a ha)
  rw [gradient_potential hP hg a ha] at h1
  simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_zero_right] at h1
  have h2 : inner ℝ (x - a) g = inner ℝ g x - inner ℝ g a := by rw [real_inner_comm, inner_sub_right]
  rw [h2] at h1
  rw [hg x hx, hg a ha]
  linarith

/-! ## Integration by parts along the field -/

/-- The derivative of `(X - a) · B₀` along the field. -/
theorem fderiv_inner_field (hP : P.IsBalanced) {X : Space → Space} (hX : P.region.IsPlasmaMap X) {a : Space}
    (ha : a ∈ P.region.carrier) :
    fderiv ℝ (fun b => inner ℝ (X b - b) (P.field b)) a (P.field a) =
      inner ℝ (X a - a) (fderiv ℝ P.field a (P.field a))
        + inner ℝ (fderiv ℝ X a (P.field a) - P.field a) (P.field a) := by
  have h1 := hX.smooth.differentiableAt ha
  have h2 := hP.smooth_field.differentiableAt ha
  have h3 : fderiv ℝ (fun b => X b - b) a = fderiv ℝ X a - ContinuousLinearMap.id ℝ Space :=
    (h1.hasFDerivAt.sub (hasFDerivAt_id a)).fderiv
  have h4 : DifferentiableAt ℝ (fun b => X b - b) a := h1.sub differentiableAt_id
  rw [fderiv_inner_apply ℝ h4 h2, h3]
  rfl

theorem smoothUpTo_inner_field (hP : P.IsBalanced) {X : Space → Space} (hX : P.region.IsPlasmaMap X) :
    SmoothUpTo P.region.carrier fun b => inner ℝ (X b - b) (P.field b) :=
  smoothUpTo_inner (smoothUpTo_sub_id hX.smooth) hP.smooth_field

theorem integral_fderiv_inner_field (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.cell) {X : Space → Space}
    (hX : P.region.IsPlasmaMap X) :
    ∫ a in P.region.cell, fderiv ℝ (fun b => inner ℝ (X b - b) (P.field b)) a (P.field a) = 0 := by
  refine integral_fderiv_field_eq_zero hP hb (smoothUpTo_inner_field hP hX) (fun a ha p hp => ?_) fun a ha => ?_
  · rw [hX.periodic a ha p hp, (hP.periodic a ha p hp).1, add_sub_add_right_eq_sub]
  · rw [hX.held a ha, sub_self, inner_zero_left]

theorem continuousOn_fderiv_inner_field (hP : P.IsBalanced) {X : Space → Space} (hX : P.region.IsPlasmaMap X) :
    ContinuousOn (fun a => fderiv ℝ (fun b => inner ℝ (X b - b) (P.field b)) a (P.field a)) P.region.carrier :=
  (smoothUpTo_inner_field hP hX).continuousOn_fderiv.clm_apply hP.smooth_field.continuousOn

/-! ## The gas -/

/-- The internal energy of an ideal gas after a change of volume by the factor `J`. -/
theorem density_mul_energy_sub {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium) {a : Space}
    (ha : a ∈ P.region.carrier) {J : ℝ} (hJ : 0 < J) :
    P.density a * (P.gas.energy (J / P.density a) (P.entropy a) - P.gas.energy (1 / P.density a) (P.entropy a)) =
      P.pressure a * (J ^ (1 - γ) - 1) / (γ - 1) := by
  obtain ⟨k, -, he⟩ := hg
  have hρ := hP.density_pos a ha
  have hγ' : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have hV : 0 < 1 / P.density a := one_div_pos.2 hρ
  have h1 : P.pressure a = k (P.entropy a) * (1 / P.density a) ^ (-γ) := by
    rw [hP.state a ha, Gas.pressure]
    have h2 : (fun V => P.gas.energy V (P.entropy a)) =ᶠ[nhds (1 / P.density a)]
        fun V => k (P.entropy a) * V ^ (1 - γ) / (γ - 1) := by
      filter_upwards [lt_mem_nhds hV] with x hx using he x hx _
    rw [h2.deriv_eq, (((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hV.ne')).const_mul
      (k (P.entropy a))).div_const (γ - 1)).deriv, show 1 - γ - 1 = -γ by ring]
    field_simp
    ring
  have h3 : (1 / P.density a) ^ (1 - γ) = 1 / P.density a * (1 / P.density a) ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hV, Real.rpow_one]
  have h4 : J / P.density a = J * (1 / P.density a) := by ring
  rw [he _ (div_pos hJ hρ), he _ hV, h4, Real.mul_rpow hJ.le hV.le, h3, h1]
  field_simp

/-! ## The identity (34) before integration -/

theorem norm_smul_sub_sq {v B : Space} {J : ℝ} (hJ : 0 < J) :
    J / 2 * ‖J⁻¹ • v - B‖ ^ 2 = ‖v‖ ^ 2 / J / 2 - inner ℝ v B + J / 2 * ‖B‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, inner_smul_left, Real.norm_of_nonneg (inv_nonneg.2 hJ.le)]
  simp only [conj_trivial]
  field_simp

/-- The function `w` is the integrand of (34) and a derivative along the field. -/
theorem w_eq {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium) (hu : P.UniformGravity)
    {X : Space → Space} (hX : P.region.IsPlasmaMap X) {a : Space} (ha : a ∈ P.region.carrier) :
    P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1 + (γ - 1) * ((fderiv ℝ X a).det - 1)) / (γ - 1)
        + (fderiv ℝ X a).det * (P.totalPressure (X a) - P.totalPressure a)
        - inner ℝ (X a - a) (∇ P.totalPressure a)
        + (fderiv ℝ X a).det / 2 * ‖(fderiv ℝ X a).det⁻¹ • fderiv ℝ X a (P.field a) - P.field a‖ ^ 2
      = P.w a (X a) (fderiv ℝ X a (P.field a)) (fderiv ℝ X a).det
        - fderiv ℝ (fun b => inner ℝ (X b - b) (P.field b)) a (P.field a) := by
  have hJ := hX.det_pos a ha
  have hγ' : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have h1 : P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1 + (γ - 1) * ((fderiv ℝ X a).det - 1)) / (γ - 1) =
      P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1) / (γ - 1) + P.pressure a * ((fderiv ℝ X a).det - 1) := by
    field_simp
  have h2 : P.totalPressure a = P.pressure a + ‖P.field a‖ ^ 2 / 2 := rfl
  rw [Plasma.w, density_mul_energy_sub hγ hg hP ha hJ,
    density_mul_potential_sub hP.toIsBalanced hu ha (hX.bijOn.mapsTo ha), fderiv_inner_field hP.toIsBalanced hX ha,
    norm_smul_sub_sq hJ, h1, inner_sub_left (fderiv ℝ X a (P.field a)), real_inner_self_eq_norm_sq]
  rw [h2]
  ring

/-- The integrand of (34) is continuous on the closed region. -/
theorem continuousOn_integrand {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium)
    (hu : P.UniformGravity) {X : Space → Space} (hX : P.region.IsPlasmaMap X) :
    ContinuousOn (fun a =>
      P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1 + (γ - 1) * ((fderiv ℝ X a).det - 1)) / (γ - 1)
        + (fderiv ℝ X a).det * (P.totalPressure (X a) - P.totalPressure a)
        - inner ℝ (X a - a) (∇ P.totalPressure a)
        + (fderiv ℝ X a).det / 2 * ‖(fderiv ℝ X a).det⁻¹ • fderiv ℝ X a (P.field a) - P.field a‖ ^ 2)
      P.region.carrier :=
  ((hP.continuousOn_w hX).sub (continuousOn_fderiv_inner_field hP.toIsBalanced hX)).congr fun _ ha =>
    w_eq hγ hg hP hu hX ha

/-- The integrand of (34) for an incompressible fluid is continuous on the closed region. -/
theorem continuousOn_incompressible_integrand (hP : P.IsBalanced) {X : Space → Space}
    (hX : P.region.IsPlasmaMap X) :
    ContinuousOn (fun a => P.totalPressure (X a) - P.totalPressure a - inner ℝ (X a - a) (∇ P.totalPressure a)
        + 1 / 2 * ‖fderiv ℝ X a (P.field a) - P.field a‖ ^ 2) P.region.carrier := by
  have h1 := hP.continuousOn_totalPressure
  have h2 := h1.comp hX.smooth.continuousOn hX.bijOn.mapsTo
  have h3 := continuousOn_gradient (smoothUpTo_totalPressure hP)
  have h4 := hX.smooth.continuousOn_fderiv.clm_apply hP.smooth_field.continuousOn
  exact ((h2.sub h1).sub ((hX.smooth.continuousOn.sub continuousOn_id).inner h3)).add
    (continuousOn_const.mul ((h4.sub hP.smooth_field.continuousOn).norm.pow 2))

/-- The change of the energy density of an incompressible fluid. -/
theorem incompressible_eq (hP : P.IsBalanced) (hu : P.UniformGravity) {X : Space → Space}
    (hX : P.region.IsPlasmaMap X) {a : Space} (ha : a ∈ P.region.carrier) :
    P.totalPressure (X a) - P.totalPressure a - inner ℝ (X a - a) (∇ P.totalPressure a)
        + 1 / 2 * ‖fderiv ℝ X a (P.field a) - P.field a‖ ^ 2
      = (P.density a * P.potential (X a) + ‖fderiv ℝ X a (P.field a)‖ ^ 2 / 2)
        - (P.density a * P.potential a + ‖P.field a‖ ^ 2 / 2) + (P.totalPressure (X a) - P.totalPressure a)
        - fderiv ℝ (fun b => inner ℝ (X b - b) (P.field b)) a (P.field a) := by
  have h1 := density_mul_potential_sub hP hu ha (hX.bijOn.mapsTo ha)
  rw [fderiv_inner_field hP hX ha, norm_sub_sq_real, inner_sub_left (fderiv ℝ X a (P.field a)),
    real_inner_self_eq_norm_sq]
  linarith

/-! ## Convex functions -/

/-- A convex function that is differentiable at a point of its domain lies above its tangent there. -/
theorem tangent_le {D : Set Space} {f : Space → ℝ} (hf : ConvexOn ℝ D f) {a x : Space} (ha : a ∈ D) (hx : x ∈ D)
    (hd : DifferentiableAt ℝ f a) : f a + inner ℝ (x - a) (∇ f a) ≤ f x := by
  have h1 : ConvexOn ℝ (AffineMap.lineMap a x ⁻¹' D : Set ℝ) (f ∘ AffineMap.lineMap a x) :=
    hf.comp_affineMap (AffineMap.lineMap a x)
  have h2 : HasDerivAt (f ∘ (AffineMap.lineMap a x : ℝ → Space)) (fderiv ℝ f a (x - a)) 0 := by
    have h3 : HasFDerivAt f (fderiv ℝ f a) (AffineMap.lineMap a x (0 : ℝ)) := by simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have h4 := h1.le_slope_of_hasDerivAt (x := 0) (y := 1) (by simpa using ha) (by simpa using hx) one_pos h2
  rw [real_inner_comm, inner_gradient_left]
  simp only [slope, Function.comp_apply, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, sub_zero, inv_one,
    vsub_eq_sub, one_smul] at h4
  linarith

end Pointwise

/-- **Theorem 11**, the identity (34), for an ideal gas with `γ > 1` in equilibrium in a bounded region of `ℝ³` with uniform
gravity or none, and for every admissible map `X`. Here `ξ = X - a`, `J = det ∇X`, and `(1/J) (B₀ · ∇) X` is the field at
`X(a)`. -/
theorem energy_sub_eq_pointwise {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity) {X : Space → Space}
    (hX : P.region.IsAdmissible X) :
    P.energy X - P.energy id = ∫ a in P.region.carrier,
      (P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1 + (γ - 1) * ((fderiv ℝ X a).det - 1)) / (γ - 1)
        + (fderiv ℝ X a).det * (P.totalPressure (X a) - P.totalPressure a)
        - inner ℝ (X a - a) (∇ P.totalPressure a)
        + (fderiv ℝ X a).det / 2 * ‖(fderiv ℝ X a).det⁻¹ • fderiv ℝ X a (P.field a) - P.field a‖ ^ 2) := by
  have hG := hP.region_regular
  have hc := Pointwise.cell_eq_carrier hG hb
  have hbc : Bornology.IsBounded P.region.cell := hc ▸ hb
  have h1 := integral_sub (hG.integrableOn_cell hbc (hP.continuousOn_w hX.1))
    (hG.integrableOn_cell hbc (Pointwise.continuousOn_fderiv_inner_field hP.toIsBalanced hX.1))
  rw [Pointwise.integral_fderiv_inner_field hP.toIsBalanced hbc hX.1, sub_zero] at h1
  rw [hP.energy_sub_energy_id hbc hX.1, ← h1, hc]
  exact setIntegral_congr_fun hG.measurableSet_carrier fun a ha => (Pointwise.w_eq hγ hg hP hu hX.1 ha).symm

/-- **Theorem 11**, the test on pairs of points (35), for an ideal gas with `γ > 1` in equilibrium in a bounded region of `ℝ³`
with uniform gravity or none. -/
theorem isMinimum_of_pointwise {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity)
    (hH : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier, P.totalPressure a + P.pressure a *
      ((max 0 (1 + (γ - 1) / γ * (inner ℝ (x - a) (∇ P.totalPressure a) / P.pressure a))) ^ (γ / (γ - 1)) - 1)
        ≤ P.totalPressure x) : P.IsMinimum := by
  intro X hX
  rw [← sub_nonneg, energy_sub_eq_pointwise hγ hg hP hb hu hX]
  refine setIntegral_nonneg hP.region_regular.measurableSet_carrier fun a ha => ?_
  have hJ := hX.1.det_pos a ha
  have hγ' : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have h0 := hH a ha (X a) (hX.1.bijOn.mapsTo ha)
  rw [mul_sub, mul_one, ← add_sub_assoc, add_comm (P.totalPressure a), sub_le_iff_le_add, ← le_sub_iff_add_le,
    add_comm (P.totalPressure (X a))] at h0
  have h1 := Enthalpy.tube_nonneg (Q := P.pressure a + P.totalPressure (X a) - P.totalPressure a) hγ
    (hP.pressure_pos a ha) hJ h0
  have h2 : 0 ≤ (fderiv ℝ X a).det / 2 *
      ‖(fderiv ℝ X a).det⁻¹ • fderiv ℝ X a (P.field a) - P.field a‖ ^ 2 := by positivity
  have h3 : P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1 + (γ - 1) * ((fderiv ℝ X a).det - 1)) / (γ - 1) =
      P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1) / (γ - 1) + P.pressure a * ((fderiv ℝ X a).det - 1) := by
    field_simp
  rw [h3]
  linarith

/-- The identity (34) for an incompressible fluid, whose maps have `J = 1`. -/
theorem incompressibleEnergy_sub_eq (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) {X : Space → Space} (hX : P.region.IsAdmissible X)
    (hJ : ∀ a ∈ P.region.carrier, (fderiv ℝ X a).det = 1) :
    P.incompressibleEnergy X - P.incompressibleEnergy id = ∫ a in P.region.carrier,
      (P.totalPressure (X a) - P.totalPressure a - inner ℝ (X a - a) (∇ P.totalPressure a)
        + 1 / 2 * ‖fderiv ℝ X a (P.field a) - P.field a‖ ^ 2) := by
  have hG := hP.region_regular
  have hc := Pointwise.cell_eq_carrier hG hb
  have hbc : Bornology.IsBounded P.region.cell := hc ▸ hb
  have c1 := hP.smooth_density.continuousOn
  have c2 := hP.smooth_potential.continuousOn
  have c3 := hP.smooth_field.continuousOn
  have c4 := hP.continuousOn_totalPressure
  have c5 := c4.comp hX.1.smooth.continuousOn hX.1.bijOn.mapsTo
  have i1 := hG.integrableOn_cell hbc ((c1.mul (c2.comp hX.1.smooth.continuousOn hX.1.bijOn.mapsTo)).add
    (((hX.1.smooth.continuousOn_fderiv.clm_apply c3).norm.pow 2).div_const 2))
  have i2 := hG.integrableOn_cell hbc ((c1.mul c2).add ((c3.norm.pow 2).div_const 2))
  have i3 := hG.integrableOn_cell hbc c5
  have i4 := hG.integrableOn_cell hbc c4
  have i5 := hG.integrableOn_cell hbc (Pointwise.continuousOn_fderiv_inner_field hP hX.1)
  have h0 := integral_comp_mul_det hG hX.1 hP.totalPressure_add
  have h1 : ∫ a in P.region.cell, P.totalPressure (X a) = ∫ a in P.region.cell, P.totalPressure a := by
    rw [← h0]
    exact setIntegral_congr_fun hG.measurableSet_cell fun a ha => by
      simp only [hJ a (hG.cell_subset ha), mul_one]
  have h2 := integral_sub ((i1.sub i2).add (i3.sub i4)) i5
  rw [integral_add' (i1.sub i2) (i3.sub i4), integral_sub' i1 i2, integral_sub' i3 i4,
    Pointwise.integral_fderiv_inner_field hP hbc hX.1] at h2
  simp only [Function.comp_apply] at h2
  rw [h1, sub_self, add_zero, sub_zero] at h2
  have h3 : P.incompressibleEnergy id = ∫ a in P.region.cell, (P.density a * P.potential a + ‖P.field a‖ ^ 2 / 2) := by
    simp [Plasma.incompressibleEnergy]
  rw [h3, Plasma.incompressibleEnergy]
  refine h2.symm.trans ?_
  rw [hc]
  exact setIntegral_congr_fun hG.measurableSet_carrier fun a ha => (Pointwise.incompressible_eq hP hu hX.1 ha).symm

set_option linter.unusedVariables false in
/-- **Theorem 11** for an incompressible fluid of uniform density, whose forces balance, in a bounded region of `ℝ³`
with uniform gravity or none, if the total pressure lies above its tangent planes at all pairs of points. -/
theorem isIncompressibleMinimum_of_pointwise (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) {ρ : ℝ} (hρ : ∀ a ∈ P.region.carrier, P.density a = ρ)
    (hH : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) ≤ P.totalPressure x) :
    P.IsIncompressibleMinimum := by
  intro X hX hJ
  rw [← sub_nonneg, incompressibleEnergy_sub_eq hP hb hu hX hJ]
  refine setIntegral_nonneg hP.region_regular.measurableSet_carrier fun a ha => ?_
  have h1 := hH a ha (X a) (hX.1.bijOn.mapsTo ha)
  have h2 : 0 ≤ 1 / 2 * ‖fderiv ℝ X a (P.field a) - P.field a‖ ^ 2 := by positivity
  linarith

/-- **Theorem 11**, last sentence: the same conclusion for this fluid if the region is convex and the total pressure is a
convex function on it. -/
theorem isIncompressibleMinimum_of_convexOn (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) {ρ : ℝ} (hρ : ∀ a ∈ P.region.carrier, P.density a = ρ)
    (hc : ConvexOn ℝ P.region.carrier P.totalPressure) : P.IsIncompressibleMinimum :=
  isIncompressibleMinimum_of_pointwise hP hb hu hρ fun _ ha _ hx =>
    Pointwise.tangent_le hc ha hx ((Pointwise.smoothUpTo_totalPressure hP).differentiableAt ha)

end PlasmaEnergy
