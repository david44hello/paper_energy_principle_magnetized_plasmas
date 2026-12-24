-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.ConvectionLinear
public import PlasmaEnergy.Pointwise

public section

/-!
# Linear stability of the isothermal atmosphere

Newcomb's criterion `γ ≥ 1 + β` (Section 4): then the isothermal atmosphere is linearly stable at every wavelength. Together
with Corollary 6 it follows that linearly stable atmospheres can be displaced to states of lower energy.

The energy is differentiated twice under the integral, as in the proof of Proposition 8. The part with the second invariant of
`∇ξ` is the divergence of a vector field without a vertical component at the plates, and what is left is a sum of squares.
-/

open scoped ContDiff Topology
open MeasureTheory Set

namespace PlasmaEnergy

namespace IsothermalLinear

open ConvectionLinear

/-! ## The energy density as a function of the amplitude -/

/-- The energy density of `a + ε ξ(a)`, with the pressure `p`, the weight `w` of the gas, the height `z`, the vertical
displacement `x`, and the square `b` of the field strength. -/
noncomputable def dns (γ p w z x b j m d v n ε : ℝ) : ℝ :=
  p / (γ - 1) * jac j m d ε ^ (1 - γ) + w * (z + ε * x) + mag b v n ε / (2 * jac j m d ε)

noncomputable def dns₁ (γ p w x b j m d v n ε : ℝ) : ℝ :=
  -p * (jac j m d ε ^ (-γ) * jac₁ j m d ε) + w * x
    + (mag₁ b v n ε / jac j m d ε - mag b v n ε * jac₁ j m d ε / jac j m d ε ^ 2) / 2

noncomputable def dns₂ (γ p b j m d v n ε : ℝ) : ℝ :=
  -p * (-γ * jac j m d ε ^ (-γ - 1) * jac₁ j m d ε ^ 2 + jac j m d ε ^ (-γ) * jac₂ m d ε)
    + (2 * b * n / jac j m d ε - 2 * mag₁ b v n ε * jac₁ j m d ε / jac j m d ε ^ 2
      - mag b v n ε * jac₂ m d ε / jac j m d ε ^ 2 + 2 * mag b v n ε * jac₁ j m d ε ^ 2 / jac j m d ε ^ 3) / 2

theorem hasDerivAt_dns {γ p w z x b j m d v n ε : ℝ} (hγ : 1 < γ) (hJ : 0 < jac j m d ε) :
    HasDerivAt (dns γ p w z x b j m d v n) (dns₁ γ p w x b j m d v n ε) ε := by
  have h1 := ((hasDerivAt_jac j m d ε).rpow_const (p := (1 - γ : ℝ)) (Or.inl hJ.ne')).const_mul (p / (γ - 1))
  have h2 := (((hasDerivAt_id ε).mul_const x).const_add z).const_mul w
  have h3 := (hasDerivAt_mag b v n ε).div ((hasDerivAt_jac j m d ε).const_mul 2) (mul_pos two_pos hJ).ne'
  refine ((h1.add h2).add h3).congr_deriv ?_
  have e : (1 - γ - 1 : ℝ) = -γ := by ring
  have e' : γ - 1 ≠ 0 := by linarith
  rw [e, dns₁]
  generalize jac j m d ε ^ (-γ) = r
  field_simp
  ring

theorem hasDerivAt_dns₁ {γ p w x b j m d v n ε : ℝ} (hJ : 0 < jac j m d ε) :
    HasDerivAt (dns₁ γ p w x b j m d v n) (dns₂ γ p b j m d v n ε) ε := by
  have h1 := (((hasDerivAt_jac j m d ε).rpow_const (p := (-γ : ℝ)) (Or.inl hJ.ne')).mul
    (hasDerivAt_jac₁ j m d ε)).const_mul (-p)
  have h3 := (hasDerivAt_mag₁ b v n ε).div (hasDerivAt_jac j m d ε) hJ.ne'
  have h4 := ((hasDerivAt_mag b v n ε).mul (hasDerivAt_jac₁ j m d ε)).div ((hasDerivAt_jac j m d ε).pow 2)
    (pow_pos hJ 2).ne'
  refine ((h1.add_const (w * x)).add ((h3.sub h4).div_const 2)).congr_deriv ?_
  simp only [dns₂, Pi.mul_apply, Pi.pow_apply]
  generalize jac j m d ε ^ (-γ) = r
  generalize jac j m d ε ^ (-γ - 1) = r'
  field_simp
  ring

/-- The second derivative at the equilibrium. -/
theorem dns₂_zero (γ p b j m d v n : ℝ) : dns₂ γ p b j m d v n 0
    = γ * p * j ^ 2 - 2 * p * m + b * n - 2 * b * v * j - b * m + b * j ^ 2 := by
  simp [dns₂, jac, jac₁, jac₂, mag, mag₁]
  ring

/-- The square of the derivative in the direction of the field. -/
noncomputable def sq₀ (ξ : Space → Space) (a : Space) : ℝ := D ξ 0 0 a ^ 2 + D ξ 1 0 a ^ 2 + D ξ 2 0 a ^ 2

theorem norm_sq_displacement₀ {ξ : Space → Space} {a : Space} (hξ : DifferentiableAt ℝ ξ a) (ε B : ℝ) :
    ‖fderiv ℝ (fun a => a + ε • ξ a) a !₂[B, 0, 0]‖ ^ 2 = mag (B ^ 2) (D ξ 0 0 a) (sq₀ ξ a) ε := by
  have he : (!₂[B, 0, 0] : Space) = B • EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp
  rw [fderiv_displacement hξ, he, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [mag, sq₀, D, -mul_eq_mul_left_iff]
  ring

/-- The internal energy of an ideal gas per unit volume of the equilibrium is `p J^(1-γ)/(γ-1)`. -/
theorem density_mul_energy {P : Plasma} {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium) {a : Space}
    (ha : a ∈ P.region.carrier) {J : ℝ} (hJ : 0 < J) :
    P.density a * P.gas.energy (J / P.density a) (P.entropy a) = P.pressure a * J ^ (1 - γ) / (γ - 1) := by
  have h1 := Pointwise.density_mul_energy_sub hγ hg hP ha two_pos
  have hρ := hP.density_pos a ha
  obtain ⟨k, -, he⟩ := hg
  have h2 : ∀ K > 0, P.gas.energy (K / P.density a) (P.entropy a) =
      K ^ (1 - γ) * P.gas.energy (1 / P.density a) (P.entropy a) := fun K hK => by
    rw [he _ (by positivity), he _ (by positivity), div_eq_mul_one_div K, Real.mul_rpow hK.le (by positivity)]
    ring
  have h3 : (2 : ℝ) ^ (1 - γ) - 1 ≠ 0 := by
    have : (2 : ℝ) ^ (1 - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  have h4 : γ - 1 ≠ 0 := by linarith
  have h5 : P.density a * P.gas.energy (1 / P.density a) (P.entropy a) = P.pressure a / (γ - 1) := by
    rw [h2 2 two_pos] at h1
    refine mul_right_cancel₀ h3 ?_
    calc _ = P.density a * (2 ^ (1 - γ) * P.gas.energy (1 / P.density a) (P.entropy a) -
          P.gas.energy (1 / P.density a) (P.entropy a)) := by ring
      _ = _ := by rw [h1]; ring
  rw [h2 J hJ]
  calc _ = J ^ (1 - γ) * (P.density a * P.gas.energy (1 / P.density a) (P.entropy a)) := by ring
    _ = _ := by rw [h5]; ring

/-! ## The part that is a divergence -/

section Parts

variable {L₀ L₁ H : ℝ} {ξ : Space → Space}

/-- The component `i` of the vector field `e^(-z) (ξ div ξ - (ξ · ∇) ξ - ξ₂ ξ)`. -/
noncomputable def flux (ξ : Space → Space) (i : Fin 3) (a : Space) : ℝ :=
  Real.exp (-a 2) * (ξ a i * dv ξ a - (ξ a 0 * D ξ i 0 a + ξ a 1 * D ξ i 1 a + ξ a 2 * D ξ i 2 a) - ξ a i * ξ a 2)

theorem contDiffAt_flux {a : Space} (h : ContDiffAt ℝ ∞ ξ a) (i : Fin 3) : ContDiffAt ℝ 1 (flux ξ i) a := by
  have hD := fun j l => contDiffAt_D h j l
  have hx := fun j => contDiffAt_comp (h.of_le (m := 1) (by simp)) j
  have he : ContDiffAt ℝ 1 (fun b : Space => Real.exp (-b 2)) a := by fun_prop
  exact he.mul ((((hx i).mul (((hD 0 0).add (hD 1 1)).add (hD 2 2))).sub ((((hx 0).mul (hD i 0)).add
    ((hx 1).mul (hD i 1))).add ((hx 2).mul (hD i 2)))).sub ((hx i).mul (hx 2)))

/-- The derivative of a function along a line. -/
theorem hasDerivAt_line {f : Space → ℝ} {a : Space} (hf : DifferentiableAt ℝ f a) (v : Space) :
    HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f a v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have h2 : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

theorem hasDerivAt_comp_line {a : Space} (h : DifferentiableAt ℝ ξ a) (j l : Fin 3) :
    HasDerivAt (fun t : ℝ => ξ (a + t • EuclideanSpace.single l (1 : ℝ)) j) (D ξ j l a) 0 := by
  have h1 : DifferentiableAt ℝ (fun b => ξ b j) a := by fun_prop
  have h2 := hasDerivAt_line h1 (EuclideanSpace.single l (1 : ℝ))
  rwa [fderiv_comp h] at h2

theorem fderiv_flux {a : Space} (h : ContDiffAt ℝ ∞ ξ a) (i l : Fin 3) :
    fderiv ℝ (flux ξ i) a (EuclideanSpace.single l 1) =
      -(EuclideanSpace.single l (1 : ℝ) : Space) 2 * flux ξ i a + Real.exp (-a 2) * (D ξ i l a * dv ξ a
        + ξ a i * (fderiv ℝ (D ξ 0 0) a (EuclideanSpace.single l 1) + fderiv ℝ (D ξ 1 1) a (EuclideanSpace.single l 1)
          + fderiv ℝ (D ξ 2 2) a (EuclideanSpace.single l 1))
        - ((D ξ 0 l a * D ξ i 0 a + ξ a 0 * fderiv ℝ (D ξ i 0) a (EuclideanSpace.single l 1))
          + (D ξ 1 l a * D ξ i 1 a + ξ a 1 * fderiv ℝ (D ξ i 1) a (EuclideanSpace.single l 1))
          + (D ξ 2 l a * D ξ i 2 a + ξ a 2 * fderiv ℝ (D ξ i 2) a (EuclideanSpace.single l 1)))
        - (D ξ i l a * ξ a 2 + ξ a i * D ξ 2 l a)) := by
  have hd : DifferentiableAt ℝ ξ a := h.differentiableAt (by simp)
  have hx := fun j => hasDerivAt_comp_line hd j l
  have hS := fun j k => hasDerivAt_line ((contDiffAt_D h j k).differentiableAt (by simp))
    (EuclideanSpace.single l (1 : ℝ))
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-(a + t • (EuclideanSpace.single l (1 : ℝ) : Space)) 2))
      (Real.exp (-a 2) * -(EuclideanSpace.single l (1 : ℝ) : Space) 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(a 2 + t * (EuclideanSpace.single l (1 : ℝ) : Space) 2))
        (-(EuclideanSpace.single l (1 : ℝ) : Space) 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ((EuclideanSpace.single l (1 : ℝ) : Space) 2)).const_add (a 2)).fun_neg
    have h2 := h1.exp
    rw [zero_mul, add_zero] at h2
    exact h2
  have h1 : HasDerivAt (fun t : ℝ => flux ξ i (a + t • EuclideanSpace.single l (1 : ℝ))) _ 0 :=
    hE.fun_mul ((((hx i).fun_mul (((hS 0 0).fun_add (hS 1 1)).fun_add (hS 2 2))).fun_sub ((((hx 0).fun_mul (hS i 0)).fun_add
      ((hx 1).fun_mul (hS i 1))).fun_add ((hx 2).fun_mul (hS i 2)))).fun_sub ((hx i).fun_mul (hx 2)))
  rw [(hasDerivAt_line ((contDiffAt_flux h i).differentiableAt (by simp)) _).unique h1]
  simp only [zero_smul, add_zero, flux, dv]
  ring

/-- The divergence of the vector field. -/
theorem div_flux {a : Space} (h : ContDiffAt ℝ ∞ ξ a) :
    fderiv ℝ (flux ξ 0) a (EuclideanSpace.single 0 1) + fderiv ℝ (flux ξ 1) a (EuclideanSpace.single 1 1)
      + fderiv ℝ (flux ξ 2) a (EuclideanSpace.single 2 1)
      = Real.exp (-a 2) * (2 * mn ξ a - 2 * ξ a 2 * dv ξ a + ξ a 2 ^ 2) := by
  have e0 : (EuclideanSpace.single 0 (1 : ℝ) : Space) 2 = 0 := by simp
  have e1 : (EuclideanSpace.single 1 (1 : ℝ) : Space) 2 = 0 := by simp
  have e2 : (EuclideanSpace.single 2 (1 : ℝ) : Space) 2 = 1 := by simp
  rw [fderiv_flux h 0 0, fderiv_flux h 1 1, fderiv_flux h 2 2, e0, e1, e2, fderiv_D_symm h 0 1 0, fderiv_D_symm h 0 2 0,
    fderiv_D_symm h 1 0 1, fderiv_D_symm h 1 2 1, fderiv_D_symm h 2 0 2, fderiv_D_symm h 2 1 2]
  simp only [flux, dv, mn]
  ring

/-- The conditions on the displacement: it is horizontal at the plates. -/
structure IsSlip (L₀ L₁ H : ℝ) (ξ : Space → Space) : Prop where
  smooth : SmoothUpTo (layer L₀ L₁ H ∅).carrier ξ
  periodic : ∀ a ∈ (layer L₀ L₁ H ∅).carrier, ∀ p ∈ (layer L₀ L₁ H ∅).periods, ξ (a + p) = ξ a
  horizontal : ∀ a ∈ plates H, ξ a 2 = 0

/-- The vector field has no vertical component at the plates. -/
theorem flux_plate (hH : 0 < H) (hξ : IsSlip L₀ L₁ H ξ) {a : Space} (ha : a ∈ plates H) : flux ξ 2 a = 0 := by
  have haS : a ∈ (layer L₀ L₁ H ∅).carrier := by
    rcases ha with h | h
    · exact ⟨h.ge, h.trans_le hH.le⟩
    · exact ⟨hH.le.trans h.ge, h.le⟩
  have hd : DifferentiableAt ℝ ξ a := (hξ.smooth.contDiffAt haS).differentiableAt (by simp)
  have h1 : ∀ k : Fin 3, k ≠ 2 → D ξ 2 k a = 0 := fun k hk => by
    refine (hasDerivAt_comp_line hd 2 k).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    refine Filter.Eventually.of_forall fun t => hξ.horizontal _ ?_
    have h2 : (a + t • (EuclideanSpace.single k (1 : ℝ) : Space)) 2 = a 2 := by simp [hk.symm]
    simpa only [plates, mem_ofPred_eq, h2] using ha
  rw [flux, hξ.horizontal a ha, h1 0 (by decide), h1 1 (by decide)]
  ring

/-- The integral of the divergence over one cell is zero. -/
theorem integral_null (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (hG : (layer L₀ L₁ H ∅).IsRegular)
    (hξ : IsSlip L₀ L₁ H ξ) : ∫ a in (layer L₀ L₁ H ∅).cell,
      Real.exp (-a 2) * (2 * mn ξ a - 2 * ξ a 2 * dv ξ a + ξ a 2 ^ 2) = 0 := by
  have hc := fun i => fun a (ha : a ∈ (layer L₀ L₁ H ∅).carrier) => contDiffAt_flux (hξ.smooth.contDiffAt ha) i
  have face : ∀ i, ∀ a ∈ (layer L₀ L₁ H ∅).carrier, a i = 0 →
      flux ξ i (a + EuclideanSpace.single i ((![L₀, L₁, H] : Fin 3 → ℝ) i)) = flux ξ i a := by
    intro i a ha h0
    have per : ∀ p ∈ (layer L₀ L₁ H ∅).periods, p 2 = 0 → flux ξ i (a + p) = flux ξ i a := fun p hp hp2 => by
      have e1 := hξ.periodic a ha p hp
      have e2 := fderiv_periodic hG hξ.smooth hξ.periodic ha hp
      have e3 : (a + p) 2 = a 2 := by rw [PiLp.add_apply, hp2, add_zero]
      simp only [flux, dv, D, e1, e2, e3]
    fin_cases i
    · exact per _ (mem_layer_periods.2 ⟨1, 0, by ext j; fin_cases j <;> simp⟩) (by simp)
    · exact per _ (mem_layer_periods.2 ⟨0, 1, by ext j; fin_cases j <;> simp⟩) (by simp)
    · have h1 : a ∈ plates H := Or.inl h0
      have h2 : a + EuclideanSpace.single 2 ((![L₀, L₁, H] : Fin 3 → ℝ) 2) ∈ plates H := Or.inr (by
        have h0' : a 2 = 0 := h0
        simp [h0'])
      exact (flux_plate hH hξ h2).trans (flux_plate hH hξ h1).symm
  have zero := fun i => integral_partial_eq_zero (held := ∅) h₀.le h₁.le hH.le i (hc i) (face i)
  have int : ∀ i, IntegrableOn (fun a => fderiv ℝ (flux ξ i) a (EuclideanSpace.single i 1)) (layer L₀ L₁ H ∅).cell :=
    fun i => integrableOn_cell fun a ha =>
      (((hc i a ha).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have t1 := integral_add (int 0) (int 1)
  have t2 := integral_add ((int 0).add (int 1)) (int 2)
  simp only [Pi.add_apply] at t2
  rw [t1, zero 0, zero 1, zero 2, add_zero, add_zero] at t2
  rw [← t2]
  exact setIntegral_congr_fun hG.measurableSet_cell fun a ha =>
    (div_flux (hξ.smooth.contDiffAt (hG.cell_subset ha))).symm

end Parts

/-- The second derivative of the energy density and the divergence are together a sum of squares. -/
theorem sum_sq {γ β p₁ E x j m v u : ℝ} : γ * (p₁ * E) * j ^ 2 - 2 * (p₁ * E) * m + 2 * β * p₁ * E * (v ^ 2 + u)
      - 2 * (2 * β * p₁ * E) * v * j - 2 * β * p₁ * E * m + 2 * β * p₁ * E * j ^ 2
      + (1 + β) * p₁ * (E * (2 * m - 2 * x * j + x ^ 2))
    = p₁ * E * ((γ - (1 + β)) * j ^ 2 + (1 + β) * (j - x) ^ 2 + 2 * β * ((v - j) ^ 2 + u)) := by
  ring

end IsothermalLinear

open ConvectionLinear IsothermalLinear

/-- **Section 4**, linear stability of the isothermal atmosphere of thickness `H > 0` for an ideal gas with `γ ≥ 1 + β` and `β`,
`p₁`, `ρ₁ > 0`. For all horizontal periods and for every displacement `ξ` that is smooth up to the plates, periodic, and
horizontal at the plates, the energy of `a + ε ξ(a)` is twice continuously differentiable near `ε = 0`, and its second
derivative at `0` is not negative. The entropy `s` is any function for which the layer is an equilibrium. -/
theorem isothermal_linearlyStable {g : Gas} {s : ℝ → ℝ} {γ β p₁ ρ₁ H L₀ L₁ : ℝ} (hβ : 0 < β) (hγ : 1 + β ≤ γ) (hp : 0 < p₁)
    (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hH : 0 < H) (h₀ : 0 < L₀) (h₁ : 0 < L₁)
    (hP : (isothermal g s β p₁ ρ₁ H L₀ L₁).IsEquilibrium) {ξ : Space → Space}
    (hξ : SmoothUpTo (layer L₀ L₁ H ∅).carrier ξ)
    (hper : ∀ a ∈ (layer L₀ L₁ H ∅).carrier, ∀ p ∈ (layer L₀ L₁ H ∅).periods, ξ (a + p) = ξ a)
    (hw : ∀ a ∈ plates H, ξ a 2 = 0) :
    ContDiffAt ℝ 2 (fun ε : ℝ => (isothermal g s β p₁ ρ₁ H L₀ L₁).energy fun a => a + ε • ξ a) 0 ∧
      0 ≤ iteratedDeriv 2 (fun ε : ℝ => (isothermal g s β p₁ ρ₁ H L₀ L₁).energy fun a => a + ε • ξ a) 0 := by
  have hγ1 : 1 < γ := by linarith
  have hslip : IsSlip L₀ L₁ H ξ := ⟨hξ, hper, hw⟩
  have hG : (layer L₀ L₁ H ∅).IsRegular := hP.region_regular
  -- the closure of the cell is compact
  set S := (layer L₀ L₁ H ∅).carrier with hS
  set A := (layer L₀ L₁ H ∅).cell with hA
  have hK : IsCompact (closure A) := isBounded_layer_cell.isCompact_closure
  have hKS : closure A ⊆ S := closure_minimal hG.cell_subset hG.isClosed
  -- the coefficients are continuous
  have cD : ∀ i l, ContinuousOn (D ξ i l) S := continuousOn_D hξ
  have cx : ContinuousOn (fun a => ξ a 2) S := fun a ha =>
    (contDiffAt_comp (hξ.contDiffAt ha) 2).continuousAt.continuousWithinAt
  have cj : ContinuousOn (dv ξ) S := ((cD 0 0).add (cD 1 1)).add (cD 2 2)
  have cm : ContinuousOn (mn ξ) S := (((cD 2 2).mul (cD 0 0)).sub ((cD 2 0).mul (cD 0 2))).add
    (((cD 2 2).mul (cD 1 1)).sub ((cD 2 1).mul (cD 1 2))) |>.add (((cD 0 0).mul (cD 1 1)).sub ((cD 0 1).mul (cD 1 0)))
  have cd : ContinuousOn (dt ξ) S := by
    unfold dt
    fun_prop
  have cn : ContinuousOn (sq₀ ξ) S := (((cD 0 0).pow 2).add ((cD 1 0).pow 2)).add ((cD 2 0).pow 2)
  have cv := cD 0 0
  -- the size of the coefficients and of the amplitude
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (cj.mono hKS)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (cm.mono hKS)
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (cd.mono hKS)
  let C : ℝ := max 0 (max C₁ (max C₂ C₃))
  have hC : 0 ≤ C := le_max_left _ _
  let δ : ℝ := 1 / (6 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hJ : ∀ ε ∈ Icc (-δ) δ, ∀ a ∈ closure A, 0 < jac (dv ξ a) (mn ξ a) (dt ξ a) ε := by
    intro ε hε a ha
    have := half_le_jac hC ((hC₁ a ha).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hC₂ a ha).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      ((hC₃ a ha).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (abs_le.2 hε)
    linarith
  -- continuity in the amplitude and the point
  have lift : ∀ {f : Space → ℝ}, ContinuousOn f S →
      ContinuousOn (fun q : ℝ × Space => f q.2) (Icc (-δ) δ ×ˢ closure A) := fun hf =>
    hf.comp continuousOn_snd fun q hq => hKS hq.2
  have lj := lift cj
  have lm := lift cm
  have ld := lift cd
  have ln := lift cn
  have lv := lift cv
  have lx := lift cx
  have lz : ContinuousOn (fun q : ℝ × Space => q.2 2) (Icc (-δ) δ ×ˢ closure A) := by fun_prop
  have lp : ContinuousOn (fun q : ℝ × Space => p₁ * Real.exp (-q.2 2)) (Icc (-δ) δ ×ˢ closure A) := by fun_prop
  have lb : ContinuousOn (fun q : ℝ × Space => 2 * β * p₁ * Real.exp (-q.2 2)) (Icc (-δ) δ ×ˢ closure A) := by fun_prop
  have lw : ContinuousOn (fun q : ℝ × Space => ρ₁ * Real.exp (-q.2 2) * ((1 + β) * p₁ / ρ₁))
      (Icc (-δ) δ ×ˢ closure A) := by fun_prop
  have le : ContinuousOn (fun q : ℝ × Space => q.1) (Icc (-δ) δ ×ˢ closure A) := continuousOn_fst
  have kJ : ContinuousOn (fun q : ℝ × Space => jac (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1) (Icc (-δ) δ ×ˢ closure A) := by
    unfold jac; fun_prop
  have kJ₁ : ContinuousOn (fun q : ℝ × Space => jac₁ (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1)
      (Icc (-δ) δ ×ˢ closure A) := by
    unfold jac₁; fun_prop
  have kJ₂ : ContinuousOn (fun q : ℝ × Space => jac₂ (mn ξ q.2) (dt ξ q.2) q.1) (Icc (-δ) δ ×ˢ closure A) := by
    unfold jac₂; fun_prop
  have kN : ContinuousOn (fun q : ℝ × Space => mag (2 * β * p₁ * Real.exp (-q.2 2)) (D ξ 0 0 q.2) (sq₀ ξ q.2) q.1)
      (Icc (-δ) δ ×ˢ closure A) := by
    unfold mag; fun_prop
  have kN₁ : ContinuousOn (fun q : ℝ × Space => mag₁ (2 * β * p₁ * Real.exp (-q.2 2)) (D ξ 0 0 q.2) (sq₀ ξ q.2) q.1)
      (Icc (-δ) δ ×ˢ closure A) := by
    unfold mag₁; fun_prop
  have hJ' : ∀ q ∈ Icc (-δ) δ ×ˢ closure A, jac (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1 ≠ 0 := fun q hq =>
    (hJ q.1 hq.1 q.2 hq.2).ne'
  have kR : ∀ e : ℝ, ContinuousOn (fun q : ℝ × Space => jac (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1 ^ e)
      (Icc (-δ) δ ×ˢ closure A) := fun e => kJ.rpow_const fun q hq => Or.inl (hJ' q hq)
  have key := contDiffAt_setIntegral (S := A) (K := closure A)
    (F := fun ε a => dns γ (p₁ * Real.exp (-a 2)) (ρ₁ * Real.exp (-a 2) * ((1 + β) * p₁ / ρ₁)) (a 2) (ξ a 2)
      (2 * β * p₁ * Real.exp (-a 2)) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 0 0 a) (sq₀ ξ a) ε)
    (F' := fun ε a => dns₁ γ (p₁ * Real.exp (-a 2)) (ρ₁ * Real.exp (-a 2) * ((1 + β) * p₁ / ρ₁)) (ξ a 2)
      (2 * β * p₁ * Real.exp (-a 2)) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 0 0 a) (sq₀ ξ a) ε)
    (F'' := fun ε a => dns₂ γ (p₁ * Real.exp (-a 2)) (2 * β * p₁ * Real.exp (-a 2)) (dv ξ a) (mn ξ a) (dt ξ a)
      (D ξ 0 0 a) (sq₀ ξ a) ε)
    hδ hK subset_closure hG.measurableSet_cell ?_ ?_ ?_
    (fun ε hε a ha => hasDerivAt_dns hγ1 (hJ ε hε a ha)) (fun ε hε a ha => hasDerivAt_dns₁ (hJ ε hε a ha))
  · -- the energy agrees with the integral for small amplitudes
    have hW : (fun ε : ℝ => (isothermal g s β p₁ ρ₁ H L₀ L₁).energy fun a => a + ε • ξ a) =ᶠ[𝓝 0] fun ε => ∫ a in A,
        dns γ (p₁ * Real.exp (-a 2)) (ρ₁ * Real.exp (-a 2) * ((1 + β) * p₁ / ρ₁)) (a 2) (ξ a 2)
          (2 * β * p₁ * Real.exp (-a 2)) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 0 0 a) (sq₀ ξ a) ε := by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hδ) hδ] with ε hε
      refine setIntegral_congr_fun hG.measurableSet_cell fun a ha => ?_
      have haS := hG.cell_subset ha
      have hd := hξ.differentiableAt haS
      have e1 := density_mul_energy hγ1 hg hP haS (hJ ε hε a (subset_closure ha))
      have e2 : ‖fderiv ℝ (fun a => a + ε • ξ a) a ((isothermal g s β p₁ ρ₁ H L₀ L₁).field a)‖ ^ 2 =
          mag (2 * β * p₁ * Real.exp (-a 2)) (D ξ 0 0 a) (sq₀ ξ a) ε := by
        change ‖fderiv ℝ (fun a => a + ε • ξ a) a !₂[√(2 * β * p₁) * Real.exp (-(a 2) / 2), 0, 0]‖ ^ 2 = _
        have h3 : Real.exp (-(a 2) / 2) ^ 2 = Real.exp (-a 2) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [norm_sq_displacement₀ hd, mul_pow, Real.sq_sqrt (by positivity), h3]
      simp only [Plasma.energyDensity]
      rw [det_displacement hd, e1, e2]
      change p₁ * Real.exp (-(a 2)) * _ / (γ - 1) + ρ₁ * Real.exp (-(a 2)) * ((1 + β) * p₁ / ρ₁ * (a + ε • ξ a) 2) + _ = _
      rw [dns, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨key.1.congr_of_eventuallyEq hW, ?_⟩
    rw [hW.iteratedDeriv_eq, key.2]
    simp only [dns₂_zero]
    have i1 : IntegrableOn (fun a => γ * (p₁ * Real.exp (-a 2)) * dv ξ a ^ 2 - 2 * (p₁ * Real.exp (-a 2)) * mn ξ a
        + 2 * β * p₁ * Real.exp (-a 2) * sq₀ ξ a - 2 * (2 * β * p₁ * Real.exp (-a 2)) * D ξ 0 0 a * dv ξ a
        - 2 * β * p₁ * Real.exp (-a 2) * mn ξ a + 2 * β * p₁ * Real.exp (-a 2) * dv ξ a ^ 2) A :=
      integrableOn_cell (held := ∅) (by fun_prop)
    have i2 : IntegrableOn (fun a => (1 + β) * p₁ * (Real.exp (-a 2) * (2 * mn ξ a - 2 * ξ a 2 * dv ξ a + ξ a 2 ^ 2))) A :=
      integrableOn_cell (held := ∅) (by fun_prop)
    have i3 := integral_add i1 i2
    rw [integral_const_mul, integral_null h₀ h₁ hH hG hslip, mul_zero, add_zero] at i3
    rw [← i3]
    refine setIntegral_nonneg hG.measurableSet_cell fun a _ => ?_
    have h5 : 0 ≤ γ - (1 + β) := sub_nonneg.2 hγ
    have h6 : sq₀ ξ a = D ξ 0 0 a ^ 2 + (D ξ 1 0 a ^ 2 + D ξ 2 0 a ^ 2) := by rw [sq₀]; ring
    rw [h6, sum_sq]
    have := Real.exp_pos (-a 2)
    positivity
  · unfold dns
    exact (((lp.div_const _).mul (kR _)).add (lw.mul (lz.add (le.mul lx)))).add
      (kN.div (continuousOn_const.mul kJ) fun q hq => mul_ne_zero two_ne_zero (hJ' q hq))
  · unfold dns₁
    exact ((lp.neg.mul ((kR _).mul kJ₁)).add (lw.mul lx)).add (((kN₁.div kJ hJ').sub
      ((kN.mul kJ₁).div (kJ.pow 2) fun q hq => pow_ne_zero 2 (hJ' q hq))).div_const 2)
  · unfold dns₂
    exact (lp.neg.mul (((continuousOn_const.mul (kR _)).mul (kJ₁.pow 2)).add ((kR _).mul kJ₂))).add
      (((((((continuousOn_const.mul lb).mul ln).div kJ hJ').sub
        (((continuousOn_const.mul kN₁).mul kJ₁).div (kJ.pow 2) fun q hq => pow_ne_zero 2 (hJ' q hq))).sub
        ((kN.mul kJ₂).div (kJ.pow 2) fun q hq => pow_ne_zero 2 (hJ' q hq))).add
        (((continuousOn_const.mul kN).mul (kJ₁.pow 2)).div (kJ.pow 3) fun q hq => pow_ne_zero 3 (hJ' q hq)))
        |>.div_const 2)

end PlasmaEnergy
