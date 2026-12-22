-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Pointwise
public import PlasmaEnergy.FieldLines

public section

/-!
# Theorem 16 and Corollary 17: a limit on the travel time of Alfvén waves
-/

open scoped ContDiff Gradient
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma}

namespace TravelTime

/-! ## The function `h(t) = k tan (k (t - T/2))` -/

/-- The function `h` solves `h' = k² + h²`. -/
theorem hasDerivAt_mul_tan {k T t : ℝ} (hk : 0 ≤ k) (hkT : k * T < Real.pi) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => k * Real.tan (k * (s - T / 2))) (k ^ 2 + (k * Real.tan (k * (t - T / 2))) ^ 2) t := by
  have h1 : Real.cos (k * (t - T / 2)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_nonneg hk ht.1], by nlinarith [mul_nonneg hk (sub_nonneg.2 ht.2)]⟩).ne'
  have h2 : HasDerivAt (fun s => k * (s - T / 2)) k t := by
    simpa using ((hasDerivAt_id t).sub_const (T / 2)).const_mul k
  have h3 := ((Real.hasDerivAt_tan h1).comp t h2).const_mul k
  have h4 : k ^ 2 + (k * Real.tan (k * (t - T / 2))) ^ 2 = k * (1 / Real.cos (k * (t - T / 2)) ^ 2 * k) := by
    generalize k * (t - T / 2) = θ at h1
    have h5 := Real.sin_sq_add_cos_sq θ
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination k ^ 2 * h5
  rw [h4]
  exact h3

/-- A bound of `h` that holds for all `T ≤ τ`. -/
theorem abs_mul_tan_le {k T τ t : ℝ} (hk : 0 ≤ k) (hT : T ≤ τ) (hkτ : k * τ < Real.pi) (ht : t ∈ Icc 0 T) :
    |k * Real.tan (k * (t - T / 2))| ≤ k * Real.tan (k * τ / 2) := by
  have h1 : 0 ≤ k * t := mul_nonneg hk ht.1
  have h2 : 0 ≤ k * (T - t) := mul_nonneg hk (sub_nonneg.2 ht.2)
  have h3 : 0 ≤ k * (τ - T) := mul_nonneg hk (sub_nonneg.2 hT)
  have h4 : k * (t - T / 2) ≤ k * τ / 2 := by linarith
  have h5 : -(k * τ / 2) ≤ k * (t - T / 2) := by linarith
  have m1 : k * (t - T / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have m2 : k * τ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have m3 : -(k * τ / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h6 := Real.strictMonoOn_tan.monotoneOn m1 m2 h4
  have h7 := Real.strictMonoOn_tan.monotoneOn m3 m1 h5
  rw [Real.tan_neg] at h7
  rw [abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨h7, h6⟩) hk

/-! ## Curves that vanish at both ends -/

variable {T : ℝ} {ξ ξ' : ℝ → Space}

theorem continuousOn_deriv_mul_tan {k : ℝ} (hk : 0 ≤ k) (hkT : k * T < Real.pi)
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (ξ' t) (Icc 0 T) t) (hξ' : ContinuousOn ξ' (Icc 0 T)) :
    ContinuousOn (fun t => (k ^ 2 + (k * Real.tan (k * (t - T / 2))) ^ 2) * ‖ξ t‖ ^ 2
      + k * Real.tan (k * (t - T / 2)) * (2 * inner ℝ (ξ t) (ξ' t))) (Icc 0 T) := by
  have h1 : ContinuousOn (fun t => k * Real.tan (k * (t - T / 2))) (Icc 0 T) := fun t ht =>
    (hasDerivAt_mul_tan hk hkT ht).continuousAt.continuousWithinAt
  have h2 : ContinuousOn ξ (Icc 0 T) := fun t ht => (hξ t ht).continuousWithinAt
  exact ((continuousOn_const.add (h1.pow 2)).mul (h2.norm.pow 2)).add
    (h1.mul (continuousOn_const.mul (h2.inner hξ')))

/-- The integral of the derivative of `h |ξ|²` is zero. -/
theorem integral_deriv_mul_tan {k : ℝ} (hk : 0 ≤ k) (hT : 0 < T) (hkT : k * T < Real.pi)
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (ξ' t) (Icc 0 T) t) (hξ' : ContinuousOn ξ' (Icc 0 T)) (h0 : ξ 0 = 0)
    (h1 : ξ T = 0) :
    ∫ t in (0 : ℝ)..T, ((k ^ 2 + (k * Real.tan (k * (t - T / 2))) ^ 2) * ‖ξ t‖ ^ 2
      + k * Real.tan (k * (t - T / 2)) * (2 * inner ℝ (ξ t) (ξ' t))) = 0 := by
  have c1 : ContinuousOn (fun t => k * Real.tan (k * (t - T / 2))) (Icc 0 T) := fun t ht =>
    (hasDerivAt_mul_tan hk hkT ht).continuousAt.continuousWithinAt
  have c2 : ContinuousOn ξ (Icc 0 T) := fun t ht => (hξ t ht).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (f := fun t => k * Real.tan (k * (t - T / 2)) * ‖ξ t‖ ^ 2) (c1.mul (c2.norm.pow 2)) (fun t ht => ?_)
    ((continuousOn_deriv_mul_tan hk hkT hξ hξ').intervalIntegrable_of_Icc hT.le)]
  · simp [h0, h1]
  · have ht' := Ioo_subset_Icc_self ht
    exact (hasDerivAt_mul_tan hk hkT ht').mul ((hξ t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).norm_sq

theorem sq_mul_integral_le {k : ℝ} (hk : 0 ≤ k) (hT : 0 < T) (hkT : k * T < Real.pi)
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (ξ' t) (Icc 0 T) t) (hξ' : ContinuousOn ξ' (Icc 0 T)) (h0 : ξ 0 = 0)
    (h1 : ξ T = 0) : k ^ 2 * ∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, ‖ξ' t‖ ^ 2 := by
  have c2 : ContinuousOn ξ (Icc 0 T) := fun t ht => (hξ t ht).continuousWithinAt
  have i1 : IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume 0 T :=
    (c2.norm.pow 2).intervalIntegrable_of_Icc hT.le
  have i2 : IntervalIntegrable (fun t => ‖ξ' t‖ ^ 2) volume 0 T :=
    (hξ'.norm.pow 2).intervalIntegrable_of_Icc hT.le
  have i3 := (continuousOn_deriv_mul_tan hk hkT hξ hξ').intervalIntegrable_of_Icc (μ := volume) hT.le
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, ((‖ξ' t‖ ^ 2 - k ^ 2 * ‖ξ t‖ ^ 2)
      + ((k ^ 2 + (k * Real.tan (k * (t - T / 2))) ^ 2) * ‖ξ t‖ ^ 2
        + k * Real.tan (k * (t - T / 2)) * (2 * inner ℝ (ξ t) (ξ' t)))) := by
    refine intervalIntegral.integral_nonneg hT.le fun t _ => ?_
    have h3 : 0 ≤ ‖ξ' t + (k * Real.tan (k * (t - T / 2))) • ξ t‖ ^ 2 := by positivity
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm] at h3
    linarith
  rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) i3, integral_deriv_mul_tan hk hT hkT hξ hξ' h0 h1,
    intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul] at h2
  linarith

end TravelTime

/-- A curve that vanishes at both ends of `[0, T]` with `T √μ ≤ π` satisfies `μ ∫ |ξ|² ≤ ∫ |ξ'|²`. -/
theorem integral_sq_le_of_travelTime {T μ : ℝ} (hT : 0 < T) (hμ : 0 ≤ μ) (hTμ : T * √μ ≤ Real.pi) {ξ ξ' : ℝ → Space}
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (ξ' t) (Icc 0 T) t) (hξ' : ContinuousOn ξ' (Icc 0 T)) (h0 : ξ 0 = 0)
    (h1 : ξ T = 0) : μ * ∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, ‖ξ' t‖ ^ 2 := by
  have h2 : Filter.Tendsto (fun k : ℝ => k ^ 2 * ∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2) (nhdsWithin (√μ) (Iio √μ))
      (nhds (μ * ∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2)) := by
    have h3 : Continuous fun k : ℝ => k ^ 2 * ∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2 := by fun_prop
    have h4 := (h3.tendsto √μ).mono_left (nhdsWithin_le_nhds (s := Iio √μ))
    rwa [Real.sq_sqrt hμ] at h4
  rcases hμ.eq_or_lt with rfl | hμ0
  · rw [zero_mul]
    exact intervalIntegral.integral_nonneg hT.le fun t _ => by positivity
  have h5 : 0 < √μ := Real.sqrt_pos.2 hμ0
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT h5] with k hk
  refine TravelTime.sq_mul_integral_le hk.1.le hT ?_ hξ hξ' h0 h1
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left hk.2 hT).trans_le hTμ

namespace TravelTime

/-! ## The displacement along a line between held walls -/

theorem hasDerivWithinAt_displacement {X : Space → Space} (hX : P.region.IsPlasmaMap X) {c : ℝ → Space} {T : ℝ}
    (hc : P.IsLine c T) : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => X (c s) - c s)
      (fderiv ℝ X (c t) (P.field (c t)) - P.field (c t)) (Icc 0 T) t := fun t ht =>
  ((hX.smooth.differentiableAt (hc.mem t ht)).hasFDerivAt.comp_hasDerivWithinAt t (hc.hasDerivWithinAt t ht)).sub
    (hc.hasDerivWithinAt t ht)

theorem continuousOn_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) : ContinuousOn c (Icc 0 T) := fun t ht =>
  (hc.hasDerivWithinAt t ht).continuousWithinAt

theorem continuousOn_deriv_displacement (hB : SmoothUpTo P.region.carrier P.field) {X : Space → Space}
    (hX : P.region.IsPlasmaMap X) {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    ContinuousOn (fun t => fderiv ℝ X (c t) (P.field (c t)) - P.field (c t)) (Icc 0 T) :=
  ((hX.smooth.continuousOn_fderiv.clm_apply hB.continuousOn).sub hB.continuousOn).comp (continuousOn_line hc) hc.mem

theorem displacement_ends {X : Space → Space} (hX : P.region.IsPlasmaMap X) {c : ℝ → Space} {T : ℝ}
    (hc : P.IsLine c T) (h0 : c 0 ∈ P.region.held) : X (c 0) - c 0 = 0 ∧ X (c T) - c T = 0 := by
  obtain ⟨-, h1⟩ | ⟨h1, -⟩ := hc.ends
  · rw [hX.held _ h0, hX.held _ h1, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  · exact absurd h0 h1

end TravelTime

set_option linter.unusedVariables false in
/-- **Theorem 16.** Let the forces balance in an incompressible fluid of density `1` in a bounded region of `ℝ³` with uniform
gravity or none. Let almost every point lie on a field line that runs between held walls in a time `T` with `T √μ ≤ π`, where
`μ ≥ 0` is a number for which (45) holds. Then the equilibrium is an absolute minimum. -/
theorem isIncompressibleMinimum_of_travelTime (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) (hρ : ∀ a ∈ P.region.carrier, P.density a = 1) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsemi : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) - μ / 2 * ‖x - a‖ ^ 2 ≤ P.totalPressure x)
    (hτ : ∀ᵐ a ∂volume.restrict P.region.carrier,
      ∃ c T, P.IsLine c T ∧ c 0 ∈ P.region.held ∧ a ∈ c '' Icc 0 T ∧ T * √μ ≤ Real.pi) :
    P.IsIncompressibleMinimum := by
  intro X hX hJ
  have hcell := Pointwise.cell_eq_carrier hP.region_regular hb
  rw [← sub_nonneg, incompressibleEnergy_sub_eq hP hb hu hX hJ, ← hcell]
  refine integral_nonneg_of_lines hP.isFlux (hcell ▸ hb)
    (Pointwise.continuousOn_incompressible_integrand hP hX.1) (fun a ha p hp => ?_) ?_
  · rw [Pointwise.period_eq_zero hP.region_regular hb ha hp, add_zero]
  filter_upwards [hτ] with a ⟨c, T, hc, h0, ha, hT⟩
  refine ⟨c, T, hc, ha, ?_⟩
  have d1 := TravelTime.hasDerivWithinAt_displacement hX.1 hc
  have d2 := TravelTime.continuousOn_deriv_displacement hP.smooth_field hX.1 hc
  obtain ⟨e0, e1⟩ := TravelTime.displacement_ends hX.1 hc h0
  have h1 := integral_sq_le_of_travelTime hc.pos hμ hT d1 d2 e0 e1
  have c1 : ContinuousOn (fun s => X (c s) - c s) (Icc 0 T) := fun t ht => (d1 t ht).continuousWithinAt
  have i1 := ((Pointwise.continuousOn_incompressible_integrand hP hX.1).comp (TravelTime.continuousOn_line hc)
    hc.mem).intervalIntegrable_of_Icc (μ := volume) hc.pos.le
  have i2 := ((d2.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hc.pos.le).const_mul (1 / 2)
  have i3 := ((c1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hc.pos.le).const_mul (μ / 2)
  have h2 := intervalIntegral.integral_mono_on hc.pos.le (i2.sub i3) i1 fun t ht => by
    have h3 := hsemi _ (hc.mem t ht) _ (hX.1.bijOn.mapsTo (hc.mem t ht))
    simp only [Function.comp_apply, Pi.pow_apply]
    linarith
  rw [intervalIntegral.integral_sub i2 i3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  simp only [Pi.pow_apply] at h2
  refine le_trans ?_ h2
  linarith

namespace TravelTime

/-! ## The pointwise estimate behind Corollary 17 -/

/-- A bound to second order in `S/p`. -/
theorem mul_rpow_le {γ p S : ℝ} (hγ : 1 < γ) (hp : 0 < p) (hS : |S| ≤ p) :
    p * (max 0 (1 + (γ - 1) / γ * (S / p))) ^ (γ / (γ - 1)) ≤ p + S + S ^ 2 / p := by
  have hγ0 : γ ≠ 0 := by positivity
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  have h1 : max 0 (1 + (γ - 1) / γ * (S / p)) ≤ Real.exp ((γ - 1) / γ * (S / p)) :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp ((γ - 1) / γ * (S / p))])
  have h2 : (max 0 (1 + (γ - 1) / γ * (S / p))) ^ (γ / (γ - 1)) ≤ Real.exp (S / p) := by
    refine (Real.rpow_le_rpow (le_max_left _ _) h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have h3 : |S / p| ≤ 1 := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_one hp).2 hS
  have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h3)).2
  calc p * (max 0 (1 + (γ - 1) / γ * (S / p))) ^ (γ / (γ - 1)) ≤ p * (1 + S / p + (S / p) ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hp.le
    _ = p + S + S ^ 2 / p := by field_simp

/-- The integrand of (34) together with the derivative of `h |ξ|²/2` is non-negative. Here `D` is the change of the
total pressure and `g` its gradient. -/
theorem integrand_add_nonneg {γ p J D h k μ : ℝ} {v B ξ g : Space} (hγ : 1 < γ) (hp : 0 < p) (hJ : 0 < J)
    (hD : inner ℝ ξ g - μ / 2 * ‖ξ‖ ^ 2 ≤ D)
    (h1 : |inner ℝ ξ g + h * inner ℝ ξ B - (k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2| ≤ p)
    (h2 : (inner ℝ ξ g + h * inner ℝ ξ B - (k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2) ^ 2 / p ≤ (k ^ 2 - μ) / 2 * ‖ξ‖ ^ 2) :
    0 ≤ (p * (J ^ (1 - γ) - 1 + (γ - 1) * (J - 1)) / (γ - 1) + J * D - inner ℝ ξ g
        + J / 2 * ‖J⁻¹ • v - B‖ ^ 2)
      + 1 / 2 * ((k ^ 2 + h ^ 2) * ‖ξ‖ ^ 2 + h * (2 * inner ℝ ξ (v - B))) := by
  have hγ' : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have h3 := mul_rpow_le hγ hp h1
  have h4 := Enthalpy.tube_nonneg (Q := p + (D + h * inner ℝ ξ B - h ^ 2 / 2 * ‖ξ‖ ^ 2)) hγ hp hJ
    (h3.trans (by linarith))
  have h5 : 0 ≤ J / 2 * ‖(J⁻¹ • v - B) + h • ξ‖ ^ 2 := by positivity
  have h6 : J / 2 * ‖(J⁻¹ • v - B) + h • ξ‖ ^ 2 = J / 2 * ‖J⁻¹ • v - B‖ ^ 2
      + h * (inner ℝ ξ v - J * inner ℝ ξ B) + J * h ^ 2 / 2 * ‖ξ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul h, mul_pow, Real.norm_eq_abs, sq_abs, inner_sub_left,
      inner_smul_left, real_inner_comm ξ v, real_inner_comm ξ B]
    simp only [conj_trivial]
    field_simp
  have h7 : p * (J ^ (1 - γ) - 1 + (γ - 1) * (J - 1)) / (γ - 1) =
      p * (J ^ (1 - γ) - 1) / (γ - 1) + p * (J - 1) := by
    field_simp
  rw [h7, inner_sub_right]
  rw [h6] at h5
  linarith

/-- The bounds that the pointwise estimate needs, if the pressure is large. -/
theorem bounds_of_le {p h k μ H d G M : ℝ} {B ξ g : Space} (hμk : μ < k ^ 2) (hh : |h| ≤ H) (hξ : ‖ξ‖ ≤ d)
    (hg : ‖g‖ ≤ G) (hB : ‖B‖ ≤ M) (hp0 : 0 < p)
    (hp : (G + H * M + (k ^ 2 + H ^ 2) / 2 * d) * d
      + 2 * (G + H * M + (k ^ 2 + H ^ 2) / 2 * d) ^ 2 / (k ^ 2 - μ) ≤ p) :
    |inner ℝ ξ g + h * inner ℝ ξ B - (k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2| ≤ p ∧
      (inner ℝ ξ g + h * inner ℝ ξ B - (k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2) ^ 2 / p ≤ (k ^ 2 - μ) / 2 * ‖ξ‖ ^ 2 := by
  have hH : 0 ≤ H := (abs_nonneg h).trans hh
  have hd : 0 ≤ d := (norm_nonneg ξ).trans hξ
  have hG : 0 ≤ G := (norm_nonneg g).trans hg
  have hM : 0 ≤ M := (norm_nonneg B).trans hB
  have hkμ : 0 < k ^ 2 - μ := sub_pos.2 hμk
  have hn := norm_nonneg ξ
  set C := G + H * M + (k ^ 2 + H ^ 2) / 2 * d with hC
  have hC0 : 0 ≤ C := by positivity
  have a1 : |inner ℝ ξ g| ≤ G * ‖ξ‖ := (abs_real_inner_le_norm ξ g).trans (by nlinarith)
  have a2 : |h * inner ℝ ξ B| ≤ H * M * ‖ξ‖ := by
    rw [abs_mul]
    calc |h| * |inner ℝ ξ B| ≤ H * (‖ξ‖ * M) :=
          mul_le_mul hh ((abs_real_inner_le_norm ξ B).trans (mul_le_mul_of_nonneg_left hB hn)) (abs_nonneg _) hH
      _ = H * M * ‖ξ‖ := by ring
  have a3 : |(k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2| ≤ (k ^ 2 + H ^ 2) / 2 * d * ‖ξ‖ := by
    have b1 : h ^ 2 ≤ H ^ 2 := sq_le_sq' (neg_le_of_abs_le hh) (le_of_abs_le hh)
    rw [abs_of_nonneg (by positivity)]
    calc (k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2 ≤ (k ^ 2 + H ^ 2) / 2 * (d * ‖ξ‖) :=
          mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      _ = (k ^ 2 + H ^ 2) / 2 * d * ‖ξ‖ := by ring
  have a4 : |inner ℝ ξ g + h * inner ℝ ξ B - (k ^ 2 + h ^ 2) / 2 * ‖ξ‖ ^ 2| ≤ C * ‖ξ‖ := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3).trans_eq ?_)
    rw [hC]
    ring
  have a5 : 0 ≤ 2 * C ^ 2 / (k ^ 2 - μ) := by positivity
  have a6 : 0 ≤ C * d := by positivity
  refine ⟨a4.trans ((mul_le_mul_of_nonneg_left hξ hC0).trans (by linarith)), ?_⟩
  rw [div_le_iff₀ hp0]
  have a7 : 2 * C ^ 2 ≤ p * (k ^ 2 - μ) := (div_le_iff₀ hkμ).1 (by linarith)
  have a8 := pow_le_pow_left₀ (abs_nonneg _) a4 2
  rw [sq_abs] at a8
  refine a8.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right a7 (sq_nonneg ‖ξ‖)]

/-- The conclusion of Corollary 17 with an explicit lower bound for the pressure. -/
theorem isMinimum_of_le_pressure {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity) {μ τ k d G M : ℝ} (hk : 0 ≤ k)
    (hμk : μ < k ^ 2) (hkτ : k * τ < Real.pi)
    (hd : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier, ‖x - a‖ ≤ d)
    (hG : ∀ a ∈ P.region.carrier, ‖∇ P.totalPressure a‖ ≤ G) (hM : ∀ a ∈ P.region.carrier, ‖P.field a‖ ≤ M)
    (hsemi : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) - μ / 2 * ‖x - a‖ ^ 2 ≤ P.totalPressure x)
    (hτ : ∀ᵐ a ∂volume.restrict P.region.carrier,
      ∃ c T, P.IsLine c T ∧ c 0 ∈ P.region.held ∧ a ∈ c '' Icc 0 T ∧ T ≤ τ)
    (hp : ∀ a ∈ P.region.carrier, (G + k * Real.tan (k * τ / 2) * M
        + (k ^ 2 + (k * Real.tan (k * τ / 2)) ^ 2) / 2 * d) * d
      + 2 * (G + k * Real.tan (k * τ / 2) * M + (k ^ 2 + (k * Real.tan (k * τ / 2)) ^ 2) / 2 * d) ^ 2 / (k ^ 2 - μ)
        ≤ P.pressure a) : P.IsMinimum := by
  intro X hX
  have hcell := Pointwise.cell_eq_carrier hP.region_regular hb
  rw [← sub_nonneg, energy_sub_eq_pointwise hγ hg hP hb hu hX, ← hcell]
  refine integral_nonneg_of_lines hP.toIsBalanced.isFlux (hcell ▸ hb)
    (Pointwise.continuousOn_integrand hγ hg hP hu hX.1) (fun a ha p hp => ?_) ?_
  · rw [Pointwise.period_eq_zero hP.region_regular hb ha hp, add_zero]
  filter_upwards [hτ] with a ⟨c, T, hc, h0, ha, hT⟩
  refine ⟨c, T, hc, ha, ?_⟩
  have hkT : k * T < Real.pi := (mul_le_mul_of_nonneg_left hT hk).trans_lt hkτ
  have d1 := hasDerivWithinAt_displacement hX.1 hc
  have d2 := continuousOn_deriv_displacement hP.smooth_field hX.1 hc
  obtain ⟨e0, e1⟩ := displacement_ends hX.1 hc h0
  have i1 := ((Pointwise.continuousOn_integrand hγ hg hP hu hX.1).comp (continuousOn_line hc)
    hc.mem).intervalIntegrable_of_Icc (μ := volume) hc.pos.le
  have i2 := (continuousOn_deriv_mul_tan hk hkT d1 d2).intervalIntegrable_of_Icc (μ := volume) hc.pos.le
  have h1 := intervalIntegral.integral_add i1 (i2.const_mul (1 / 2))
  rw [intervalIntegral.integral_const_mul, integral_deriv_mul_tan hk hc.pos hkT d1 d2 e0 e1, mul_zero, add_zero] at h1
  refine le_of_le_of_eq ?_ h1
  refine intervalIntegral.integral_nonneg hc.pos.le fun t ht => ?_
  have m1 := hc.mem t ht
  have m2 := hX.1.bijOn.mapsTo m1
  have h2 := hP.pressure_pos _ m1
  obtain ⟨b1, b2⟩ := bounds_of_le hμk (abs_mul_tan_le hk hT hkτ ht) (hd _ m1 _ m2) (hG _ m1) (hM _ m1) h2 (hp _ m1)
  exact integrand_add_nonneg hγ h2 (hX.1.det_pos _ m1) (by linarith [hsemi _ m1 _ m2]) b1 b2

end TravelTime

set_option linter.unusedVariables false in
/-- **Corollary 17.** As in Theorem 16, but with one bound `τ` for the times `T` of almost every line and `τ √μ < π`. For an
ideal gas with `γ > 1`, density `1`, the same field, and the pressure `p₀ + p₁` with a uniform `p₁`, the equilibrium is an
absolute minimum among all admissible maps if `p₁` is large enough. The entropy `s` is any function for which
the new state is an equilibrium. -/
theorem isMinimum_of_travelTime {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsBalanced)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity)
    (hρ : ∀ a ∈ P.region.carrier, P.density a = 1) {μ τ : ℝ} (hμ : 0 ≤ μ)
    (hsemi : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) - μ / 2 * ‖x - a‖ ^ 2 ≤ P.totalPressure x)
    (hτ : ∀ᵐ a ∂volume.restrict P.region.carrier,
      ∃ c T, P.IsLine c T ∧ c 0 ∈ P.region.held ∧ a ∈ c '' Icc 0 T ∧ T ≤ τ) (hτμ : τ * √μ < Real.pi) :
    ∃ p₂ : ℝ, ∀ p₁ ≥ p₂, ∀ s : Space → ℝ,
      ({ P with pressure := fun a => P.pressure a + p₁, entropy := s } : Plasma).IsEquilibrium →
      ({ P with pressure := fun a => P.pressure a + p₁, entropy := s } : Plasma).IsMinimum := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, √μ < k ∧ k * τ < Real.pi := by
    have h1 : Filter.Tendsto (fun k : ℝ => k * τ) (nhdsWithin (√μ) (Ioi √μ)) (nhds (√μ * τ)) :=
      ((continuous_id.mul continuous_const).tendsto √μ).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually_lt_const (show √μ * τ < Real.pi by rwa [mul_comm])
    exact (h2.and self_mem_nhdsWithin).exists.imp fun k hk => ⟨hk.2, hk.1⟩
  have hk : 0 ≤ k := (Real.sqrt_nonneg μ).trans hk1.le
  have hμk : μ < k ^ 2 := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg μ) hk1)).1 hk1
  have hK : IsCompact P.region.carrier := Metric.isCompact_of_isClosed_isBounded hP.region_regular.isClosed hb
  obtain ⟨d, hd⟩ := Metric.isBounded_iff.1 hb
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn
    (Pointwise.continuousOn_gradient (Pointwise.smoothUpTo_totalPressure hP))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hP.smooth_field.continuousOn
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hP.smooth_pressure.continuousOn
  refine ⟨N + ((G + k * Real.tan (k * τ / 2) * M + (k ^ 2 + (k * Real.tan (k * τ / 2)) ^ 2) / 2 * d) * d
      + 2 * (G + k * Real.tan (k * τ / 2) * M + (k ^ 2 + (k * Real.tan (k * τ / 2)) ^ 2) / 2 * d) ^ 2 / (k ^ 2 - μ)),
    fun p₁ hp₁ s hP' => ?_⟩
  have h1 : ({ P with pressure := fun a => P.pressure a + p₁, entropy := s } : Plasma).totalPressure =
      fun a => P.totalPressure a + p₁ := by
    funext a
    simp only [Plasma.totalPressure]
    ring
  have h2 : ∀ a, ∇ (fun a => P.totalPressure a + p₁) a = ∇ P.totalPressure a := fun a => by
    simp only [gradient, fderiv_add_const]
  refine TravelTime.isMinimum_of_le_pressure (μ := μ) (τ := τ) (k := k) (d := d) (G := G) (M := M) hγ hg hP' hb hu hk
    hμk hk2 (fun a ha x hx => ?_) (fun a ha => ?_) hM (fun a ha x hx => ?_) ?_ fun a ha => ?_
  · rw [← dist_eq_norm]
    exact hd hx ha
  · rw [h1, h2]
    exact hG a ha
  · rw [h1, h2]
    linarith [hsemi a ha x hx]
  · filter_upwards [hτ] with a ⟨c, T, hc, h⟩
    exact ⟨c, T, ⟨hc.pos, hc.mem, hc.hasDerivWithinAt, hc.inner_notMem_held, hc.ends⟩, h⟩
  · have h3 := neg_le_of_abs_le (hN a ha)
    show _ ≤ P.pressure a + p₁
    linarith

end PlasmaEnergy
