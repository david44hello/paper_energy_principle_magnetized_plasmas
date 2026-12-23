-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LemmaOne
public import PlasmaEnergy.Layer
public import PlasmaEnergy.LinearForm
public import PlasmaEnergy.UpperBound

@[expose] public section

/-!
# Proposition 8: linear stability

For a displacement `ξ` the energy of `a + ε ξ(a)` is an integral of an explicit function of `ε`. It is differentiated
twice under the integral. The part of the second derivative with the second invariant of `∇ξ` is integrated by parts, and
the rest is bounded from below by a vertical derivative, whose integral is zero.
-/

open scoped ContDiff Topology
open MeasureTheory Set

namespace PlasmaEnergy

namespace ConvectionLinear

/-! ## Two derivatives under the integral -/

section Parameter

variable {S K : Set Space} {δ : ℝ} {F F' F'' : ℝ → Space → ℝ}

theorem section_continuousOn (hF : ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (Icc (-δ) δ ×ˢ K)) {ε : ℝ}
    (hε : ε ∈ Icc (-δ) δ) : ContinuousOn (F ε) K :=
  hF.comp (f := fun a : Space => (ε, a)) (by fun_prop) fun _ ha => ⟨hε, ha⟩

theorem section_integrableOn (hK : IsCompact K) (hS : S ⊆ K)
    (hF : ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (Icc (-δ) δ ×ˢ K)) {ε : ℝ} (hε : ε ∈ Icc (-δ) δ) :
    IntegrableOn (F ε) S :=
  ((section_continuousOn hF hε).integrableOn_compact hK).mono_set hS

/-- The derivative of an integral over a bounded set with respect to a parameter. -/
theorem hasDerivAt_setIntegral (hK : IsCompact K) (hS : S ⊆ K) (hSm : MeasurableSet S)
    (hF : ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (Icc (-δ) δ ×ˢ K))
    (hF' : ContinuousOn (fun q : ℝ × Space => F' q.1 q.2) (Icc (-δ) δ ×ˢ K))
    (hd : ∀ ε ∈ Icc (-δ) δ, ∀ a ∈ K, HasDerivAt (fun t => F t a) (F' ε a) ε) {ε : ℝ} (hε : ε ∈ Ioo (-δ) δ) :
    HasDerivAt (fun t => ∫ a in S, F t a) (∫ a in S, F' ε a) ε := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF'
  have hn : Ioo (-δ) δ ∈ 𝓝 ε := isOpen_Ioo.mem_nhds hε
  have hfin : volume S < ⊤ := (measure_mono hS).trans_lt hK.measure_lt_top
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) hn ?_
    (section_integrableOn hK hS hF (Ioo_subset_Icc_self hε))
    (section_integrableOn hK hS hF' (Ioo_subset_Icc_self hε)).aestronglyMeasurable ?_
    (integrableOn_const hfin.ne) ?_).2
  · filter_upwards [hn] with t ht
    exact (section_integrableOn hK hS hF (Ioo_subset_Icc_self ht)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hSm] with a ha t ht
    exact hC (t, a) ⟨Ioo_subset_Icc_self ht, hS ha⟩
  · filter_upwards [ae_restrict_mem hSm] with a ha t ht
    exact hd t (Ioo_subset_Icc_self ht) a (hS ha)

theorem continuousOn_setIntegral (hK : IsCompact K) (hS : S ⊆ K) (hSm : MeasurableSet S)
    (hF : ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (Icc (-δ) δ ×ˢ K)) :
    ContinuousOn (fun t => ∫ a in S, F t a) (Icc (-δ) δ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF
  have hfin : volume S < ⊤ := (measure_mono hS).trans_lt hK.measure_lt_top
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun t ht => (section_integrableOn hK hS hF ht).aestronglyMeasurable) (fun t ht => ?_)
    (integrableOn_const hfin.ne) ?_
  · filter_upwards [ae_restrict_mem hSm] with a ha using hC (t, a) ⟨ht, hS ha⟩
  · filter_upwards [ae_restrict_mem hSm] with a ha
    exact hF.comp (f := fun t : ℝ => (t, a)) (by fun_prop) fun _ ht => ⟨ht, hS ha⟩

/-- An integral over a bounded set is twice continuously differentiable in a parameter, and its second derivative is the
integral of the second derivative. -/
theorem contDiffAt_setIntegral (hδ : 0 < δ) (hK : IsCompact K) (hS : S ⊆ K) (hSm : MeasurableSet S)
    (hF : ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (Icc (-δ) δ ×ˢ K))
    (hF' : ContinuousOn (fun q : ℝ × Space => F' q.1 q.2) (Icc (-δ) δ ×ˢ K))
    (hF'' : ContinuousOn (fun q : ℝ × Space => F'' q.1 q.2) (Icc (-δ) δ ×ˢ K))
    (hd : ∀ ε ∈ Icc (-δ) δ, ∀ a ∈ K, HasDerivAt (fun t => F t a) (F' ε a) ε)
    (hd' : ∀ ε ∈ Icc (-δ) δ, ∀ a ∈ K, HasDerivAt (fun t => F' t a) (F'' ε a) ε) :
    ContDiffAt ℝ 2 (fun t => ∫ a in S, F t a) 0 ∧
      iteratedDeriv 2 (fun t => ∫ a in S, F t a) 0 = ∫ a in S, F'' 0 a := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have d1 : ∀ ε ∈ Ioo (-δ) δ, HasDerivAt (fun t => ∫ a in S, F t a) (∫ a in S, F' ε a) ε := fun ε hε =>
    hasDerivAt_setIntegral hK hS hSm hF hF' hd hε
  have d2 : ∀ ε ∈ Ioo (-δ) δ, HasDerivAt (fun t => ∫ a in S, F' t a) (∫ a in S, F'' ε a) ε := fun ε hε =>
    hasDerivAt_setIntegral hK hS hSm hF' hF'' hd' hε
  have e1 : EqOn (deriv fun t => ∫ a in S, F t a) (fun t => ∫ a in S, F' t a) (Ioo (-δ) δ) := fun ε hε =>
    (d1 ε hε).deriv
  have e2 : EqOn (deriv fun t => ∫ a in S, F' t a) (fun t => ∫ a in S, F'' t a) (Ioo (-δ) δ) := fun ε hε =>
    (d2 ε hε).deriv
  constructor
  · have c2 : ContDiffOn ℝ 0 (fun t => ∫ a in S, F'' t a) (Ioo (-δ) δ) :=
      contDiffOn_zero.2 ((continuousOn_setIntegral hK hS hSm hF'').mono Ioo_subset_Icc_self)
    have c1 : ContDiffOn ℝ (0 + 1) (fun t => ∫ a in S, F' t a) (Ioo (-δ) δ) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
        ⟨fun ε hε => (d2 ε hε).differentiableAt.differentiableWithinAt, by simp, c2.congr e2⟩
    have c0 : ContDiffOn ℝ (0 + 1 + 1) (fun t => ∫ a in S, F t a) (Ioo (-δ) δ) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
        ⟨fun ε hε => (d1 ε hε).differentiableAt.differentiableWithinAt, by simp, c1.congr e1⟩
    have h3 : (0 + 1 + 1 : ℕ∞ω) = 2 := by norm_num
    rw [h3] at c0
    exact c0.contDiffAt (isOpen_Ioo.mem_nhds h0)
  · have h4 : (deriv fun t => ∫ a in S, F t a) =ᶠ[𝓝 0] fun t => ∫ a in S, F' t a :=
      e1.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0)
    rw [iteratedDeriv_succ, iteratedDeriv_one, h4.deriv_eq]
    exact (d2 0 h0).deriv

end Parameter

/-! ## The energy density as a function of the amplitude -/

/-- The Jacobian determinant `1 + ε j + ε² m + ε³ d` and its first two derivatives. -/
noncomputable def jac (j m d ε : ℝ) : ℝ := 1 + ε * j + ε ^ 2 * m + ε ^ 3 * d

noncomputable def jac₁ (j m d ε : ℝ) : ℝ := j + 2 * ε * m + 3 * ε ^ 2 * d

noncomputable def jac₂ (m d ε : ℝ) : ℝ := 2 * m + 6 * ε * d

/-- The square `b (1 + 2 ε v + ε² n)` of the transported field and its first derivative. -/
noncomputable def mag (b v n ε : ℝ) : ℝ := b * (1 + 2 * ε * v + ε ^ 2 * n)

noncomputable def mag₁ (b v n ε : ℝ) : ℝ := b * (2 * v + 2 * ε * n)

theorem hasDerivAt_jac (j m d ε : ℝ) : HasDerivAt (jac j m d) (jac₁ j m d ε) ε := by
  have h := (((hasDerivAt_id ε).mul_const j).const_add 1).add ((((hasDerivAt_id ε).pow 2).mul_const m).add
    (((hasDerivAt_id ε).pow 3).mul_const d))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp [jac₁]; ring
  · simp [jac]; ring

theorem hasDerivAt_jac₁ (j m d ε : ℝ) : HasDerivAt (jac₁ j m d) (jac₂ m d ε) ε := by
  have h := ((((hasDerivAt_id ε).mul_const (2 * m)).const_add j)).add
    (((hasDerivAt_id ε).pow 2).mul_const (3 * d))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp [jac₂]; ring
  · simp [jac₁]; ring

theorem hasDerivAt_mag (b v n ε : ℝ) : HasDerivAt (mag b v n) (mag₁ b v n ε) ε := by
  have h := ((((hasDerivAt_id ε).mul_const (2 * v)).const_add 1).add
    (((hasDerivAt_id ε).pow 2).mul_const n)).const_mul b
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp [mag₁, -mul_eq_mul_left_iff]
  · simp [mag, -mul_eq_mul_left_iff]; ring

theorem hasDerivAt_mag₁ (b v n ε : ℝ) : HasDerivAt (mag₁ b v n) (2 * b * n) ε := by
  have h := (((hasDerivAt_id ε).mul_const (2 * n)).const_add (2 * v)).const_mul b
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · ring
  · simp [mag₁, -mul_eq_mul_left_iff]; ring

/-- The energy density of `a + ε ξ(a)`, with `p` the pressure, `z` the height, `x` the vertical displacement. -/
noncomputable def dens (p z x b j m d v n ε : ℝ) : ℝ :=
  3 / 2 * p * jac j m d ε ^ (1 - 5 / 3 : ℝ) + 20 * (z + ε * x) + mag b v n ε / (2 * jac j m d ε)

noncomputable def dens₁ (p x b j m d v n ε : ℝ) : ℝ :=
  -p * (jac j m d ε ^ (-(5 / 3) : ℝ) * jac₁ j m d ε) + 20 * x
    + (mag₁ b v n ε / jac j m d ε - mag b v n ε * jac₁ j m d ε / jac j m d ε ^ 2) / 2

noncomputable def dens₂ (p b j m d v n ε : ℝ) : ℝ :=
  -p * (-(5 / 3) * jac j m d ε ^ (-(5 / 3) - 1 : ℝ) * jac₁ j m d ε ^ 2 + jac j m d ε ^ (-(5 / 3) : ℝ) * jac₂ m d ε)
    + (2 * b * n / jac j m d ε - 2 * mag₁ b v n ε * jac₁ j m d ε / jac j m d ε ^ 2
      - mag b v n ε * jac₂ m d ε / jac j m d ε ^ 2 + 2 * mag b v n ε * jac₁ j m d ε ^ 2 / jac j m d ε ^ 3) / 2

theorem hasDerivAt_dens {p z x b j m d v n ε : ℝ} (hJ : 0 < jac j m d ε) :
    HasDerivAt (dens p z x b j m d v n) (dens₁ p x b j m d v n ε) ε := by
  have h1 := ((hasDerivAt_jac j m d ε).rpow_const (p := (1 - 5 / 3 : ℝ)) (Or.inl hJ.ne')).const_mul (3 / 2 * p)
  have h2 := (((hasDerivAt_id ε).mul_const x).const_add z).const_mul 20
  have h3 := (hasDerivAt_mag b v n ε).div ((hasDerivAt_jac j m d ε).const_mul 2) (mul_pos two_pos hJ).ne'
  refine ((h1.add h2).add h3).congr_deriv ?_
  have e : (1 - 5 / 3 - 1 : ℝ) = -(5 / 3) := by norm_num
  rw [e, dens₁]
  field_simp
  ring

theorem hasDerivAt_dens₁ {p x b j m d v n ε : ℝ} (hJ : 0 < jac j m d ε) :
    HasDerivAt (dens₁ p x b j m d v n) (dens₂ p b j m d v n ε) ε := by
  have h1 := (((hasDerivAt_jac j m d ε).rpow_const (p := (-(5 / 3) : ℝ)) (Or.inl hJ.ne')).mul
    (hasDerivAt_jac₁ j m d ε)).const_mul (-p)
  have h3 := (hasDerivAt_mag₁ b v n ε).div (hasDerivAt_jac j m d ε) hJ.ne'
  have h4 := ((hasDerivAt_mag b v n ε).mul (hasDerivAt_jac₁ j m d ε)).div ((hasDerivAt_jac j m d ε).pow 2)
    (pow_pos hJ 2).ne'
  refine ((h1.add_const (20 * x)).add ((h3.sub h4).div_const 2)).congr_deriv ?_
  simp only [dens₂, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- The second derivative at the equilibrium. -/
theorem dens₂_zero (p b j m d v n : ℝ) : dens₂ p b j m d v n 0
    = 5 / 3 * p * j ^ 2 - 2 * p * m + b * n - 2 * b * v * j - b * m + b * j ^ 2 := by
  simp [dens₂, jac, jac₁, jac₂, mag, mag₁]
  ring

/-- For small `ε` the determinant is at least `1/2`. -/
theorem half_le_jac {j m d C ε : ℝ} (hC : 0 ≤ C) (hj : |j| ≤ C) (hm : |m| ≤ C) (hd : |d| ≤ C)
    (hε : |ε| ≤ 1 / (6 * (C + 1))) : 1 / 2 ≤ jac j m d ε := by
  have h1 : |ε| * (6 * (C + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hε
  have h0 := abs_nonneg ε
  have h2 : |ε| ≤ 1 := by nlinarith
  have a1 : |ε * j| ≤ |ε| * C := by rw [abs_mul]; gcongr
  have a2 : |ε ^ 2 * m| ≤ |ε| * C := by
    rw [abs_mul, abs_pow]
    have : |ε| ^ 2 ≤ |ε| := by nlinarith
    gcongr
  have a3 : |ε ^ 3 * d| ≤ |ε| * C := by
    rw [abs_mul, abs_pow]
    have : |ε| ^ 3 ≤ |ε| := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
    gcongr
  have b1 := (abs_le.1 a1).1
  have b2 := (abs_le.1 a2).1
  have b3 := (abs_le.1 a3).1
  rw [jac]
  nlinarith

/-! ## The derivative of a displacement in coordinates -/

/-- The derivative of the component `i` in the direction `k`. -/
noncomputable def D (ξ : Space → Space) (i k : Fin 3) (a : Space) : ℝ := fderiv ℝ ξ a (EuclideanSpace.single k 1) i

/-- The divergence. -/
noncomputable def dv (ξ : Space → Space) (a : Space) : ℝ := D ξ 0 0 a + D ξ 1 1 a + D ξ 2 2 a

/-- The sum of the principal minors of order two. -/
noncomputable def mn (ξ : Space → Space) (a : Space) : ℝ :=
  (D ξ 2 2 a * D ξ 0 0 a - D ξ 2 0 a * D ξ 0 2 a) + (D ξ 2 2 a * D ξ 1 1 a - D ξ 2 1 a * D ξ 1 2 a)
    + (D ξ 0 0 a * D ξ 1 1 a - D ξ 0 1 a * D ξ 1 0 a)

/-- The determinant. -/
noncomputable def dt (ξ : Space → Space) (a : Space) : ℝ :=
  D ξ 0 0 a * D ξ 1 1 a * D ξ 2 2 a - D ξ 0 0 a * D ξ 1 2 a * D ξ 2 1 a - D ξ 0 1 a * D ξ 1 0 a * D ξ 2 2 a
    + D ξ 0 1 a * D ξ 1 2 a * D ξ 2 0 a + D ξ 0 2 a * D ξ 1 0 a * D ξ 2 1 a - D ξ 0 2 a * D ξ 1 1 a * D ξ 2 0 a

/-- The square of the vertical derivative. -/
noncomputable def sq (ξ : Space → Space) (a : Space) : ℝ := D ξ 0 2 a ^ 2 + D ξ 1 2 a ^ 2 + D ξ 2 2 a ^ 2

theorem det_coord (A : Space →L[ℝ] Space) : A.det =
    (Matrix.of fun i j : Fin 3 => A (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

theorem fderiv_displacement {ξ : Space → Space} {a : Space} (hξ : DifferentiableAt ℝ ξ a) (ε : ℝ) :
    fderiv ℝ (fun a => a + ε • ξ a) a = ContinuousLinearMap.id ℝ Space + ε • fderiv ℝ ξ a :=
  ((hasFDerivAt_id a).add (hξ.hasFDerivAt.const_smul ε)).fderiv

theorem det_displacement {ξ : Space → Space} {a : Space} (hξ : DifferentiableAt ℝ ξ a) (ε : ℝ) :
    (fderiv ℝ (fun a => a + ε • ξ a) a).det = jac (dv ξ a) (mn ξ a) (dt ξ a) ε := by
  rw [fderiv_displacement hξ, det_coord, Matrix.det_fin_three]
  simp [jac, dv, mn, dt, D]
  ring

theorem norm_sq_displacement {ξ : Space → Space} {a : Space} (hξ : DifferentiableAt ℝ ξ a) (ε B : ℝ) :
    ‖fderiv ℝ (fun a => a + ε • ξ a) a !₂[0, 0, B]‖ ^ 2 = mag (B ^ 2) (D ξ 2 2 a) (sq ξ a) ε := by
  have he : (!₂[0, 0, B] : Space) = B • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp
  rw [fderiv_displacement hξ, he, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [mag, sq, D, -mul_eq_mul_left_iff]
  ring

/-! ## Integration by parts -/

section Parts

variable {L₀ L₁ : ℝ} {ξ : Space → Space}

theorem contDiffAt_comp {n : ℕ∞ω} {f : Space → Space} {a : Space} (hf : ContDiffAt ℝ n f a) (i : Fin 3) :
    ContDiffAt ℝ n (fun b => f b i) a :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp a hf

theorem contDiffAt_D {a : Space} (hξ : ContDiffAt ℝ ∞ ξ a) (i k : Fin 3) : ContDiffAt ℝ 1 (D ξ i k) a :=
  contDiffAt_comp ((hξ.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiffAt_const) i

theorem continuousOn_D {S : Set Space} (hξ : SmoothUpTo S ξ) (i k : Fin 3) : ContinuousOn (D ξ i k) S := fun _ ha =>
  (contDiffAt_D (hξ.contDiffAt ha) i k).continuousAt.continuousWithinAt

theorem fderiv_comp {f : Space → Space} {a : Space} (hf : DifferentiableAt ℝ f a) (i : Fin 3) (v : Space) :
    fderiv ℝ (fun b => f b i) a v = fderiv ℝ f a v i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp a hf.hasFDerivAt).fderiv
  exact congrArg (fun A : Space →L[ℝ] ℝ => A v) h

theorem fderiv_D {a : Space} (hξ : ContDiffAt ℝ ∞ ξ a) (i k : Fin 3) (v : Space) :
    fderiv ℝ (D ξ i k) a v = fderiv ℝ (fderiv ℝ ξ) a v (EuclideanSpace.single k 1) i := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ ξ) a :=
    (hξ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun b => fderiv ℝ ξ b (EuclideanSpace.single k 1))
      ((fderiv ℝ (fderiv ℝ ξ) a).flip (EuclideanSpace.single k 1)) a := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ)) a)
  have h3 := fderiv_comp h2.differentiableAt i v
  rw [h2.fderiv] at h3
  exact h3

/-- The second derivatives are symmetric. -/
theorem fderiv_D_symm {a : Space} (hξ : ContDiffAt ℝ ∞ ξ a) (i k l : Fin 3) :
    fderiv ℝ (D ξ i k) a (EuclideanSpace.single l 1) = fderiv ℝ (D ξ i l) a (EuclideanSpace.single k 1) := by
  have h : IsSymmSndFDerivAt ℝ ξ a := hξ.isSymmSndFDerivAt (by simp)
  rw [fderiv_D hξ, fderiv_D hξ, h.eq]

/-- The conditions on the displacement in the layer of height one. -/
structure IsDisplacement (L₀ L₁ : ℝ) (ξ : Space → Space) : Prop where
  smooth : SmoothUpTo (layer L₀ L₁ 1 (plates 1)).carrier ξ
  periodic : ∀ a ∈ (layer L₀ L₁ 1 (plates 1)).carrier, ∀ p ∈ (layer L₀ L₁ 1 (plates 1)).periods, ξ (a + p) = ξ a
  held : ∀ a ∈ plates 1, ξ a = 0

theorem fderiv_periodic {G : Region} (hG : G.IsRegular) (hs : SmoothUpTo G.carrier ξ)
    (hp : ∀ a ∈ G.carrier, ∀ p ∈ G.periods, ξ (a + p) = ξ a) {a p : Space} (ha : a ∈ G.carrier)
    (hpG : p ∈ G.periods) : fderiv ℝ ξ (a + p) = fderiv ℝ ξ a := by
  have h1 : ContinuousOn (fun b => fderiv ℝ ξ (b + p)) G.carrier :=
    hs.continuousOn_fderiv.comp (by fun_prop) fun b hb => hG.add_mem b hb p hpG
  have h2 : EqOn (fun b => fderiv ℝ ξ (b + p)) (fderiv ℝ ξ) (interior G.carrier) := by
    intro b hb
    have h3 : (fun x => ξ (x + p)) =ᶠ[𝓝 b] ξ := by
      filter_upwards [isOpen_interior.mem_nhds hb] with x hx using hp x (interior_subset hx) p hpG
    have h4 := h3.fderiv_eq (𝕜 := ℝ)
    rwa [fderiv_comp_add_right] at h4
  exact h2.of_subset_closure h1 hs.continuousOn_fderiv interior_subset hG.closure_interior.ge ha

theorem single_mem_periods {i : Fin 3} (hi : i ≠ 2) :
    EuclideanSpace.single i ((![L₀, L₁, 1] : Fin 3 → ℝ) i) ∈ (layer L₀ L₁ 1 (plates 1)).periods := by
  rw [mem_layer_periods]
  fin_cases i
  · exact ⟨1, 0, by ext j; fin_cases j <;> simp⟩
  · exact ⟨0, 1, by ext j; fin_cases j <;> simp⟩
  · exact absurd rfl hi

theorem fderiv_height (a v : Space) (c d : ℝ) : fderiv ℝ (fun b : Space => c + d * b 2) a v = d * v 2 := by
  have h : HasFDerivAt (fun b : Space => c + d * b 2) (d • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ)) a :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul d).const_add c
  rw [h.fderiv]
  simp

/-- A minor of `∇ξ`, times an affine function of the height, integrated by parts twice. -/
theorem integral_minor (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hξ : IsDisplacement L₀ L₁ ξ) (c d : ℝ) (i k : Fin 3)
    (hk : k ≠ 2) :
    ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, ((c + d * a 2) * (D ξ i i a * D ξ k k a - D ξ i k a * D ξ k i a)
      + d * (EuclideanSpace.single i (1 : ℝ) : Space) 2 * ξ a i * D ξ k k a) = 0 := by
  have hG : (layer L₀ L₁ 1 (plates 1)).IsRegular := layer_plates_isRegular h₀ h₁ one_pos
  set S := (layer L₀ L₁ 1 (plates 1)).carrier with hS
  have cq : ∀ a : Space, ContDiffAt ℝ 1 (fun b : Space => c + d * b 2) a := fun a => by fun_prop
  have cx : ∀ a ∈ S, ContDiffAt ℝ 1 (fun b => ξ b i) a := fun a ha =>
    contDiffAt_comp ((hξ.smooth.contDiffAt ha).of_le (by simp)) i
  have ch : ∀ j l : Fin 3, ∀ a ∈ S, ContDiffAt ℝ 1 (fun b => (c + d * b 2) * ξ b i * D ξ j l b) a :=
    fun j l a ha => ((cq a).mul (cx a ha)).mul (contDiffAt_D (hξ.smooth.contDiffAt ha) j l)
  -- the values on opposite faces
  have face : ∀ j l m : Fin 3, ∀ a ∈ S, a m = 0 →
      (fun b : Space => (c + d * b 2) * ξ b i * D ξ j l b)
        (a + EuclideanSpace.single m ((![L₀, L₁, 1] : Fin 3 → ℝ) m)) = (c + d * a 2) * ξ a i * D ξ j l a := by
    intro j l m a ha h0
    rcases eq_or_ne m 2 with rfl | hm
    · have e1 : ξ a = 0 := hξ.held a (Or.inl h0)
      have e2 : ξ (a + EuclideanSpace.single 2 ((![L₀, L₁, 1] : Fin 3 → ℝ) 2)) = 0 :=
        hξ.held _ (Or.inr (by simp [h0]))
      simp only [e1, e2, PiLp.zero_apply, mul_zero, zero_mul]
    · have hp := single_mem_periods (L₀ := L₀) (L₁ := L₁) hm
      have e1 := hξ.periodic a ha _ hp
      have e2 := fderiv_periodic hG hξ.smooth hξ.periodic ha hp
      have e3 : (a + EuclideanSpace.single m ((![L₀, L₁, 1] : Fin 3 → ℝ) m)) 2 = a 2 := by
        simp [hm.symm]
      simp only [e1, D, e2, e3]
  have der : ∀ j l m : Fin 3, ∀ a ∈ S, fderiv ℝ (fun b => (c + d * b 2) * ξ b i * D ξ j l b) a
      (EuclideanSpace.single m 1) = (c + d * a 2) * ξ a i * fderiv ℝ (D ξ j l) a (EuclideanSpace.single m 1)
        + D ξ j l a * ((c + d * a 2) * D ξ i m a + ξ a i * (d * (EuclideanSpace.single m (1 : ℝ) : Space) 2)) := by
    intro j l m a ha
    have hx := hξ.smooth.contDiffAt ha
    have d1 := (cq a).differentiableAt (by simp)
    have d2 := (cx a ha).differentiableAt (by simp)
    have d4 : DifferentiableAt ℝ (fun b : Space => (c + d * b 2) * ξ b i) a := d1.mul d2
    have d3 := (contDiffAt_D hx j l).differentiableAt (by simp)
    rw [fderiv_fun_mul d4 d3, fderiv_fun_mul d1 d2]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_height,
      fderiv_comp (hx.differentiableAt (by simp)) i]
    rfl
  have i1 := integral_partial_eq_zero (held := plates 1) h₀.le h₁.le zero_le_one i (ch k k)
    (face k k i)
  have i2 := integral_partial_eq_zero (held := plates 1) h₀.le h₁.le zero_le_one k (ch k i)
    (face k i k)
  have cont : ∀ j l m : Fin 3, ContinuousOn (fun a => fderiv ℝ (fun b => (c + d * b 2) * ξ b i * D ξ j l b) a
      (EuclideanSpace.single m 1)) S := fun j l m a ha =>
    (((ch j l a ha).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have i3 := integral_sub (integrableOn_cell (held := plates 1) (cont k k i))
    (integrableOn_cell (held := plates 1) (cont k i k))
  rw [i1, i2, sub_zero] at i3
  rw [← i3]
  refine setIntegral_congr_fun hG.measurableSet_cell fun a ha => ?_
  have haS := hG.cell_subset ha
  have e4 : (EuclideanSpace.single k (1 : ℝ) : Space) 2 = 0 := by simp [hk.symm]
  simp only [der _ _ _ a haS, fderiv_D_symm (hξ.smooth.contDiffAt haS) k i k, e4]
  ring

/-- A function on `[0, 1]` with a continuous derivative agrees there with a function that is continuously differentiable
everywhere. -/
theorem exists_extension {r r' : ℝ → ℝ} (hr : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt r (r' z) z)
    (hr' : ContinuousOn r' (Icc 0 1)) : ∃ R e : ℝ → ℝ, (∀ z, HasDerivAt R (e z) z) ∧ ContDiff ℝ 1 R ∧
      (∀ z ∈ Icc (0 : ℝ) 1, R z = r z) ∧ ∀ z ∈ Icc (0 : ℝ) 1, e z = r' z := by
  let e : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict r')
  have he : Continuous e := (continuousOn_iff_continuous_domRestrict.1 hr').Icc_extend'
  have hee : ∀ z ∈ Icc (0 : ℝ) 1, e z = r' z := fun z hz => IccExtend_of_mem _ _ hz
  let R : ℝ → ℝ := fun z => r 0 + ∫ t in (0 : ℝ)..z, e t
  have hR : ∀ z, HasDerivAt R (e z) z := fun z => (he.integral_hasStrictDerivAt 0 z).hasDerivAt.const_add _
  refine ⟨R, e, hR, ?_, fun z hz => ?_, hee⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun z => (hR z).differentiableAt, ?_⟩
    rwa [funext fun z => (hR z).deriv]
  · have hsub : uIcc 0 z ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2
    have h1 : ∫ t in (0 : ℝ)..z, e t = r z - r 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [hee t (hsub ht)]; exact hr t (hsub ht)) (he.intervalIntegrable _ _)
    simp only [R, h1]; ring

/-- The integral of the vertical derivative of `r(a 2) ξ₂²` is zero. -/
theorem integral_vertical (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hξ : IsDisplacement L₀ L₁ ξ) {r r' : ℝ → ℝ}
    (hr : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt r (r' z) z) (hr' : ContinuousOn r' (Icc 0 1)) :
    ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, (r' (a 2) * ξ a 2 ^ 2 + 2 * r (a 2) * ξ a 2 * D ξ 2 2 a) = 0 := by
  have hG : (layer L₀ L₁ 1 (plates 1)).IsRegular := layer_plates_isRegular h₀ h₁ one_pos
  set S := (layer L₀ L₁ 1 (plates 1)).carrier with hS
  obtain ⟨R, e, hR, hRC, hRr, hee⟩ := exists_extension hr hr'
  have cx : ∀ a ∈ S, ContDiffAt ℝ 1 (fun b => ξ b 2) a := fun a ha =>
    contDiffAt_comp ((hξ.smooth.contDiffAt ha).of_le (by simp)) 2
  have ch : ∀ a ∈ S, ContDiffAt ℝ 1 (fun b : Space => R (b 2) * ξ b 2 ^ 2) a := fun a ha =>
    (hRC.contDiffAt.comp a (by fun_prop : ContDiffAt ℝ 1 (fun b : Space => b 2) a)).mul ((cx a ha).pow 2)
  have i1 := integral_partial_eq_zero (held := plates 1) h₀.le h₁.le zero_le_one 2 ch fun a ha h0 => by
    have e1 : ξ a = 0 := hξ.held a (Or.inl h0)
    have e2 : ξ (a + EuclideanSpace.single 2 ((![L₀, L₁, 1] : Fin 3 → ℝ) 2)) = 0 :=
      hξ.held _ (Or.inr (by simp [h0]))
    simp only [e1, e2, PiLp.zero_apply]
    simp
  rw [← i1]
  refine setIntegral_congr_fun hG.measurableSet_cell fun a ha => ?_
  have haS := hG.cell_subset ha
  have hz : a 2 ∈ Icc (0 : ℝ) 1 := haS
  have hx := (hξ.smooth.contDiffAt haS).differentiableAt (by simp)
  have f0 : HasFDerivAt (fun b : Space => b 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
  have f1 : HasFDerivAt (fun b : Space => R (b 2)) (e (a 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ)) a :=
    (hR (a 2)).comp_hasFDerivAt a f0
  have f2 := ((cx a haS).differentiableAt (by simp)).hasFDerivAt
  have f3 := (f1.mul (f2.pow 2)).fderiv
  have f4 : fderiv ℝ (fun b : Space => R (b 2) * ξ b 2 ^ 2) a (EuclideanSpace.single 2 1)
      = e (a 2) * ξ a 2 ^ 2 + 2 * R (a 2) * ξ a 2 * D ξ 2 2 a := by
    refine (congrArg (fun A : Space →L[ℝ] ℝ => A (EuclideanSpace.single 2 1)) f3).trans ?_
    simp [fderiv_comp hx, D]
    ring
  simp only [f4, hee _ hz, hRr _ hz]

/-- The part of the second derivative with the second invariant of `∇ξ`. -/
theorem integral_null (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hξ : IsDisplacement L₀ L₁ ξ) (c : ℝ) :
    ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, ((c - 40 * a 2) * mn ξ a - 40 * ξ a 2 * dv ξ a) = 0 := by
  have hG : (layer L₀ L₁ 1 (plates 1)).IsRegular := layer_plates_isRegular h₀ h₁ one_pos
  have cD := continuousOn_D hξ.smooth
  have cx : ∀ i, ContinuousOn (fun a => ξ a i) (layer L₀ L₁ 1 (plates 1)).carrier := fun i a ha =>
    (contDiffAt_comp (hξ.smooth.contDiffAt ha) i).continuousAt.continuousWithinAt
  have cz : ContinuousOn (fun a : Space => a 2) (layer L₀ L₁ 1 (plates 1)).carrier := by fun_prop
  have int : ∀ i k : Fin 3, IntegrableOn (fun a => (c + -40 * a 2) * (D ξ i i a * D ξ k k a - D ξ i k a * D ξ k i a)
      + -40 * (EuclideanSpace.single i (1 : ℝ) : Space) 2 * ξ a i * D ξ k k a) (layer L₀ L₁ 1 (plates 1)).cell :=
    fun i k => integrableOn_cell (((continuousOn_const.add (continuousOn_const.mul cz)).mul
      (((cD i i).mul (cD k k)).sub ((cD i k).mul (cD k i)))).add ((continuousOn_const.mul (cx i)).mul (cD k k)))
  have intv : IntegrableOn (fun a => (fun _ => (0 : ℝ)) (a 2) * ξ a 2 ^ 2 + 2 * (fun _ => (20 : ℝ)) (a 2) * ξ a 2 * D ξ 2 2 a)
      (layer L₀ L₁ 1 (plates 1)).cell :=
    integrableOn_cell ((continuousOn_const.mul ((cx 2).pow 2)).add ((continuousOn_const.mul (cx 2)).mul (cD 2 2)))
  have j1 := integral_minor h₀ h₁ hξ c (-40) 2 0 (by decide)
  have j2 := integral_minor h₀ h₁ hξ c (-40) 2 1 (by decide)
  have j3 := integral_minor h₀ h₁ hξ c (-40) 0 1 (by decide)
  have j4 := integral_vertical h₀ h₁ hξ (r := fun _ => 20) (r' := fun _ => 0) (fun z _ => hasDerivAt_const z _)
    continuousOn_const
  have t1 := integral_add (int 2 0) (int 2 1)
  have t2 := integral_add ((int 2 0).add (int 2 1)) (int 0 1)
  have t3 := integral_sub (((int 2 0).add (int 2 1)).add (int 0 1)) intv
  simp only [Pi.add_apply] at t2 t3
  rw [t2, t1, j1, j2, j3, j4] at t3
  simp only [add_zero, sub_zero] at t3
  rw [← t3]
  refine setIntegral_congr_fun hG.measurableSet_cell fun a _ => ?_
  simp [mn, dv]
  ring

end Parts

/-! ## The second variation -/

/-- The inequality between the second derivative of the energy density and the vertical derivative. -/
theorem dens₂_ge {p b x v j m n r r' u : ℝ} (hb : 47 / 20 ≤ b) (hn : n = u + v ^ 2) (hu : 0 ≤ u)
    (h : r' * x ^ 2 + 2 * r * x * v ≤ 5 / 3 * p * j ^ 2 - 40 * x * j + 47 / 20 * (v - j) ^ 2) :
    r' * x ^ 2 + 2 * r * x * v - ((2 * p + b) * m - 40 * x * j)
      ≤ 5 / 3 * p * j ^ 2 - 2 * p * m + b * n - 2 * b * v * j - b * m + b * j ^ 2 := by
  have h1 : 47 / 20 * (v - j) ^ 2 ≤ b * (v - j) ^ 2 := by gcongr
  have h2 : 0 ≤ b * u := mul_nonneg (by linarith) hu
  subst hn
  nlinarith

end ConvectionLinear

open ConvectionLinear

/-- **Proposition 8**, linear stability. If `B² ≥ 47/20`, the layer in equilibrium with an ideal gas, `γ = 5/3`, is linearly
stable for all horizontal periods, so against displacements of every wavelength. The entropy `s` is any function for which
the layer is an equilibrium. -/
theorem convectionLayer_linearlyStable {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB : 47 / 20 ≤ B ^ 2) :
    (convectionLayer g s B L₀ L₁).LinearlyStable := by
  refine ⟨(frontier_layer one_pos).symm, isBounded_layer_cell, fun ξ hs hp hh => ?_⟩
  have hξ : IsDisplacement L₀ L₁ ξ := ⟨hs, hp, hh⟩
  have hG : (layer L₀ L₁ 1 (plates 1)).IsRegular := layer_plates_isRegular h₀ h₁ one_pos
  obtain ⟨k, -, hk⟩ := hg
  have hk' : ∀ a ∈ (layer L₀ L₁ 1 (plates 1)).carrier, k (s a) = 21 - 20 * a 2 := fun a ha => by
    have h1 := hP.state a ha
    simp only [convectionLayer, div_one] at h1
    rw [h1, Gas.pressure_one (by norm_num) hk]
  -- the closure of the cell is compact
  set S := (layer L₀ L₁ 1 (plates 1)).carrier with hS
  set Q := (layer L₀ L₁ 1 (plates 1)).cell with hQ
  have hK : IsCompact (closure Q) := isBounded_layer_cell.isCompact_closure
  have hKS : closure Q ⊆ S := closure_minimal hG.cell_subset hG.isClosed
  -- the coefficients are continuous
  have cD : ∀ i l, ContinuousOn (D ξ i l) S := continuousOn_D hs
  have cx : ContinuousOn (fun a => ξ a 2) S := fun a ha =>
    (contDiffAt_comp (hs.contDiffAt ha) 2).continuousAt.continuousWithinAt
  have cj : ContinuousOn (dv ξ) S := ((cD 0 0).add (cD 1 1)).add (cD 2 2)
  have cm : ContinuousOn (mn ξ) S := (((cD 2 2).mul (cD 0 0)).sub ((cD 2 0).mul (cD 0 2))).add
    (((cD 2 2).mul (cD 1 1)).sub ((cD 2 1).mul (cD 1 2))) |>.add (((cD 0 0).mul (cD 1 1)).sub ((cD 0 1).mul (cD 1 0)))
  have cd : ContinuousOn (dt ξ) S := by
    unfold dt
    fun_prop
  have cn : ContinuousOn (sq ξ) S := (((cD 0 2).pow 2).add ((cD 1 2).pow 2)).add ((cD 2 2).pow 2)
  have cv := cD 2 2
  -- the size of the coefficients and of the amplitude
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (cj.mono hKS)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (cm.mono hKS)
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (cd.mono hKS)
  let C : ℝ := max 0 (max C₁ (max C₂ C₃))
  have hC : 0 ≤ C := le_max_left _ _
  let δ : ℝ := 1 / (6 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hJ : ∀ ε ∈ Icc (-δ) δ, ∀ a ∈ closure Q, 0 < jac (dv ξ a) (mn ξ a) (dt ξ a) ε := by
    intro ε hε a ha
    have := half_le_jac hC ((hC₁ a ha).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hC₂ a ha).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      ((hC₃ a ha).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (abs_le.2 hε)
    linarith
  -- continuity in the amplitude and the point
  have lift : ∀ {f : Space → ℝ}, ContinuousOn f S →
      ContinuousOn (fun q : ℝ × Space => f q.2) (Icc (-δ) δ ×ˢ closure Q) := fun hf =>
    hf.comp continuousOn_snd fun q hq => hKS hq.2
  have lj := lift cj
  have lm := lift cm
  have ld := lift cd
  have ln := lift cn
  have lv := lift cv
  have lx := lift cx
  have lz : ContinuousOn (fun q : ℝ × Space => q.2 2) (Icc (-δ) δ ×ˢ closure Q) := by fun_prop
  have le : ContinuousOn (fun q : ℝ × Space => q.1) (Icc (-δ) δ ×ˢ closure Q) := continuousOn_fst
  have kJ : ContinuousOn (fun q : ℝ × Space => jac (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1) (Icc (-δ) δ ×ˢ closure Q) := by
    unfold jac; fun_prop
  have kJ₁ : ContinuousOn (fun q : ℝ × Space => jac₁ (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1)
      (Icc (-δ) δ ×ˢ closure Q) := by
    unfold jac₁; fun_prop
  have kJ₂ : ContinuousOn (fun q : ℝ × Space => jac₂ (mn ξ q.2) (dt ξ q.2) q.1) (Icc (-δ) δ ×ˢ closure Q) := by
    unfold jac₂; fun_prop
  have kN : ContinuousOn (fun q : ℝ × Space => mag (B ^ 2) (D ξ 2 2 q.2) (sq ξ q.2) q.1)
      (Icc (-δ) δ ×ˢ closure Q) := by
    unfold mag; fun_prop
  have kN₁ : ContinuousOn (fun q : ℝ × Space => mag₁ (B ^ 2) (D ξ 2 2 q.2) (sq ξ q.2) q.1)
      (Icc (-δ) δ ×ˢ closure Q) := by
    unfold mag₁; fun_prop
  have hJ' : ∀ q ∈ Icc (-δ) δ ×ˢ closure Q, jac (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1 ≠ 0 := fun q hq =>
    (hJ q.1 hq.1 q.2 hq.2).ne'
  have kR : ∀ e : ℝ, ContinuousOn (fun q : ℝ × Space => jac (dv ξ q.2) (mn ξ q.2) (dt ξ q.2) q.1 ^ e)
      (Icc (-δ) δ ×ˢ closure Q) := fun e => kJ.rpow_const fun q hq => Or.inl (hJ' q hq)
  have key := contDiffAt_setIntegral (S := Q) (K := closure Q)
    (F := fun ε a => dens (21 - 20 * a 2) (a 2) (ξ a 2) (B ^ 2) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 2 2 a) (sq ξ a) ε)
    (F' := fun ε a => dens₁ (21 - 20 * a 2) (ξ a 2) (B ^ 2) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 2 2 a) (sq ξ a) ε)
    (F'' := fun ε a => dens₂ (21 - 20 * a 2) (B ^ 2) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 2 2 a) (sq ξ a) ε)
    hδ hK subset_closure hG.measurableSet_cell ?_ ?_ ?_
    (fun ε hε a ha => hasDerivAt_dens (hJ ε hε a ha)) (fun ε hε a ha => hasDerivAt_dens₁ (hJ ε hε a ha))
  · -- the energy agrees with the integral for small amplitudes
    have hW : (fun ε : ℝ => (convectionLayer g s B L₀ L₁).energy fun a => a + ε • ξ a) =ᶠ[𝓝 0] fun ε => ∫ a in Q,
        dens (21 - 20 * a 2) (a 2) (ξ a 2) (B ^ 2) (dv ξ a) (mn ξ a) (dt ξ a) (D ξ 2 2 a) (sq ξ a) ε := by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hδ) hδ] with ε hε
      refine setIntegral_congr_fun hG.measurableSet_cell fun a ha => ?_
      have haS := hG.cell_subset ha
      have hd := hs.differentiableAt haS
      have h1 := hJ ε hε a (subset_closure ha)
      simp only [Plasma.energyDensity, convectionLayer, div_one, one_mul]
      rw [norm_sq_displacement hd, det_displacement hd, hk _ h1, hk' a haS, dens]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨key.1.congr_of_eventuallyEq hW, ?_⟩
    rw [hW.iteratedDeriv_eq, key.2]
    simp only [dens₂_zero]
    obtain ⟨r, r', hr, hr', hle⟩ := LinearForm.exists_riccati
    have cz : ContinuousOn (fun a : Space => a 2) S := by fun_prop
    have cr : ContinuousOn (fun a : Space => r (a 2)) S :=
      ContinuousOn.comp (t := Icc (0 : ℝ) 1) (fun z hz => (hr z hz).continuousAt.continuousWithinAt) cz fun a ha => ha
    have cr' : ContinuousOn (fun a : Space => r' (a 2)) S := hr'.comp cz fun a ha => ha
    have i1 : IntegrableOn (fun a => r' (a 2) * ξ a 2 ^ 2 + 2 * r (a 2) * ξ a 2 * D ξ 2 2 a) Q :=
      integrableOn_cell (held := plates 1) ((cr'.mul (cx.pow 2)).add (((continuousOn_const.mul cr).mul cx).mul cv))
    have i2 : IntegrableOn (fun a => (42 + B ^ 2 - 40 * a 2) * mn ξ a - 40 * ξ a 2 * dv ξ a) Q :=
      integrableOn_cell (held := plates 1) (by fun_prop)
    have i3 := integral_sub i1 i2
    rw [integral_vertical h₀ h₁ hξ hr hr', integral_null h₀ h₁ hξ, sub_zero] at i3
    rw [← i3]
    refine setIntegral_mono_on (i1.sub i2) (integrableOn_cell (held := plates 1) (by fun_prop)) hG.measurableSet_cell
      fun a ha => ?_
    have hz : a 2 ∈ Icc (0 : ℝ) 1 := hG.cell_subset ha
    have h5 := dens₂_ge (m := mn ξ a) (n := sq ξ a) (u := D ξ 0 2 a ^ 2 + D ξ 1 2 a ^ 2) hB rfl (by positivity)
      (hle (a 2) hz (ξ a 2) (D ξ 2 2 a) (dv ξ a))
    refine le_trans (le_of_eq ?_) h5
    ring
  · unfold dens
    exact ((((continuousOn_const.sub (continuousOn_const.mul lz)).const_mul _).mul (kR _)).add
      (continuousOn_const.mul (lz.add (le.mul lx)))).add (kN.div (continuousOn_const.mul kJ) fun q hq =>
        mul_ne_zero two_ne_zero (hJ' q hq))
  · unfold dens₁
    exact (((continuousOn_const.sub (continuousOn_const.mul lz)).neg.mul ((kR _).mul kJ₁)).add
      (continuousOn_const.mul lx)).add (((kN₁.div kJ hJ').sub ((kN.mul kJ₁).div (kJ.pow 2) fun q hq =>
        pow_ne_zero 2 (hJ' q hq))).div_const 2)
  · unfold dens₂
    exact ((continuousOn_const.sub (continuousOn_const.mul lz)).neg.mul (((continuousOn_const.mul (kR _)).mul
      (kJ₁.pow 2)).add ((kR _).mul kJ₂))).add (((((continuousOn_const.mul ln).div kJ hJ').sub
        (((continuousOn_const.mul kN₁).mul kJ₁).div (kJ.pow 2) fun q hq => pow_ne_zero 2 (hJ' q hq))).sub
        ((kN.mul kJ₂).div (kJ.pow 2) fun q hq => pow_ne_zero 2 (hJ' q hq))).add
        (((continuousOn_const.mul kN).mul (kJ₁.pow 2)).div (kJ.pow 3) fun q hq => pow_ne_zero 3 (hJ' q hq))
        |>.div_const 2)

end PlasmaEnergy
