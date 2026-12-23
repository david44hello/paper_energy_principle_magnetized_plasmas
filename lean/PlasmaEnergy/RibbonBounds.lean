-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.RibbonSmooth

public section

/-!
# Bounds for the ribbon map that are uniform in the thickness
-/

open scoped ContDiff
open Set

namespace PlasmaEnergy

variable {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ : ℝ}

/-- The dependence of the spacing on the thickness is multiplicative. -/
private theorem sheetSpacing_eq_mul_unit (c : ℝ) (v : ℝ × ℝ) :
    sheetSpacing Ψ J h c v =
      h (Function.invFun (Ψ c) v).1 *
        sheetSpacing Ψ J (fun _ => 1) c v := by
  simp only [sheetSpacing, one_mul, mul_div_assoc]

/-- For a fixed parameter in `[0, 1]`, the shift is smooth in the spatial variables. -/
private theorem contDiff_sheetShift_fixed
    (hΨ : IsSheetFamily Ψ J) (hh : ContDiff ℝ ∞ h)
    (hκ : ContDiff ℝ ∞ κ) (hκ1 : ∀ t, κ t ∈ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ × ℝ => sheetShift Ψ J h κ τ v s) := by
  have hc : ∀ t : ℝ, τ * κ t ∈ Icc (0 : ℝ) 1 := by
    intro t
    constructor
    · exact mul_nonneg hτ.1 (hκ1 t).1
    · calc
        τ * κ t ≤ τ * 1 := mul_le_mul_of_nonneg_left (hκ1 t).2 hτ.1
        _ = τ := mul_one τ
        _ ≤ 1 := hτ.2
  have hspacing :
      ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        sheetSpacing Ψ J h (τ * κ p.1) p.2) :=
    contDiff_sheetSpacing hΨ hh (contDiff_const.mul hκ) hc
  have hswap :
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hF :
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
        sheetSpacing Ψ J h (τ * κ p.2) p.1 - h p.1.1) := by
    exact (hspacing.comp hswap).sub (hh.comp (contDiff_fst.fst))
  simpa only [sheetShift] using
    (ParameterIntegral.contDiff_integral hF 0 s)

/-- The spatial derivative of an unshifted sheet is controlled by the derivative of its thickness. -/
private theorem norm_fderiv_sheet_base_le
    (hh : ContDiff ℝ ∞ h) {m s : ℝ} (hm : 0 < m)
    (hdm : ∀ q, |deriv h q| ≤ m) (hs : s ∈ Icc (-1 : ℝ) 1)
    (v : ℝ × ℝ) :
    ‖fderiv ℝ (fun w : ℝ × ℝ => s * h w.1) v‖ ≤ m := by
  have hd : HasDerivAt h (deriv h v.1) v.1 :=
    (hh.differentiable (by simp) v.1).hasDerivAt
  have hscalar :
      HasDerivAt (fun q : ℝ => s * h q) (s * deriv h v.1) v.1 :=
    hd.const_mul s
  have hfirst :
      HasFDerivAt (fun w : ℝ × ℝ => s * h w.1)
        ((s * deriv h v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) v := by
    exact hscalar.comp_hasFDerivAt v
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hcoeff : |s * deriv h v.1| ≤ m := by
    calc
      |s * deriv h v.1| = |s| * |deriv h v.1| := abs_mul _ _
      _ ≤ 1 * m :=
        mul_le_mul (abs_le.mpr hs) (hdm v.1) (abs_nonneg _) (by norm_num)
      _ = m := one_mul _
  rw [hfirst.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hm.le ?_
  intro w
  change ‖(s * deriv h v.1) * w.1‖ ≤ m * ‖w‖
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hcoeff (norm_fst_le w) (norm_nonneg _) hm.le

/-- A continuous map has a positive uniform norm bound on a compact set. -/
private theorem exists_pos_bound_on_compact
    {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F]
    {S : Set E} (hS : IsCompact S) {f : E → F} (hf : Continuous f) :
    ∃ C > 0, ∀ x ∈ S, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left _ _)

/-- The unit spacing, its spatial derivative, and the spatial derivative of the inverse
family have common bounds on a bounded spatial set. These bounds involve no thickness. -/
private theorem exists_uniform_geometry_estimate
    (hΨ : IsSheetFamily Ψ J) {Q : Set (ℝ × ℝ)} (hQ : Bornology.IsBounded Q) :
    ∃ C > 0, ∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∈ Q,
      |sheetSpacing Ψ J (fun _ => 1) c v| ≤ C ∧
      ‖fderiv ℝ (fun w : ℝ × ℝ => sheetSpacing Ψ J (fun _ => 1) c w) v‖ ≤ C ∧
      ‖fderiv ℝ (Function.invFun (Ψ c)) v‖ ≤ C := by
  let T : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
    fun p => Function.invFun (Ψ (Real.smoothTransition p.2)) p.1
  let K : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => sheetSpacing Ψ J (fun _ => 1) (Real.smoothTransition p.2) p.1
  have htransition :
      ∀ r : ℝ, Real.smoothTransition r ∈ Icc (0 : ℝ) 1 := by
    intro r
    exact ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hswap :
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hT : ContDiff ℝ ∞ T := by
    exact
      (contDiff_invFun hΨ Real.smoothTransition.contDiff htransition).comp hswap
  have hK : ContDiff ℝ ∞ K := by
    exact
      (contDiff_sheetSpacing hΨ (h := fun _ => 1) contDiff_const
        Real.smoothTransition.contDiff htransition).comp hswap
  have hcompact : IsCompact (closure Q ×ˢ Icc (0 : ℝ) 1) :=
    hQ.isCompact_closure.prod isCompact_Icc
  obtain ⟨C₀, hC₀, hbound₀⟩ :=
    exists_pos_bound_on_compact hcompact hK.continuous
  obtain ⟨C₁, hC₁, hbound₁⟩ :=
    exists_pos_bound_on_compact hcompact
      (ParameterIntegral.contDiff_partialDerivative hK).continuous
  obtain ⟨C₂, hC₂, hbound₂⟩ :=
    exists_pos_bound_on_compact hcompact
      (ParameterIntegral.contDiff_partialDerivative hT).continuous
  refine ⟨C₀ + C₁ + C₂, by linarith, ?_⟩
  intro c hc v hv
  have himage : c ∈ Real.smoothTransition '' Icc (0 : ℝ) 1 := by
    have hc' :
        c ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) := by
      simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using hc
    exact
      (intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        Real.smoothTransition.continuous.continuousOn) hc'
  obtain ⟨r, hr, hrc⟩ := himage
  have hp : (v, r) ∈ closure Q ×ˢ Icc (0 : ℝ) 1 :=
    ⟨subset_closure hv, hr⟩
  have hKD :
      ParameterIntegral.partialDerivative K (v, r) =
        fderiv ℝ
          (fun w : ℝ × ℝ =>
            sheetSpacing Ψ J (fun _ => 1) (Real.smoothTransition r) w) v := by
    exact (ParameterIntegral.partial_hasFDerivAt hK v r).fderiv.symm
  have hTD :
      ParameterIntegral.partialDerivative T (v, r) =
        fderiv ℝ (Function.invFun (Ψ (Real.smoothTransition r))) v := by
    exact (ParameterIntegral.partial_hasFDerivAt hT v r).fderiv.symm
  have h₀ :
      |sheetSpacing Ψ J (fun _ => 1) (Real.smoothTransition r) v| ≤ C₀ := by
    simpa only [K, Real.norm_eq_abs] using hbound₀ (v, r) hp
  have h₁ := hbound₁ (v, r) hp
  have h₂ := hbound₂ (v, r) hp
  rw [hKD] at h₁
  rw [hTD] at h₂
  rw [← hrc]
  exact ⟨h₀.trans (by linarith), h₁.trans (by linarith), h₂.trans (by linarith)⟩

/-- The spacing and its spatial derivative are uniformly controlled by the thickness
and its first derivative on a bounded spatial set. -/
private theorem exists_uniform_spacing_estimate
    (hΨ : IsSheetFamily Ψ J) {Q : Set (ℝ × ℝ)} (hQ : Bornology.IsBounded Q) :
    ∃ B > 0, ∀ (h : ℝ → ℝ),
      ContDiff ℝ ∞ h → ∀ m > 0,
      (∀ q, |h q| ≤ m) → (∀ q, |deriv h q| ≤ m) →
      ∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∈ Q,
      |sheetSpacing Ψ J h c v| ≤ B * m ∧
      ‖fderiv ℝ (fun w : ℝ × ℝ => sheetSpacing Ψ J h c w) v‖ ≤ B * m := by
  obtain ⟨C, hC, hgeometry⟩ := exists_uniform_geometry_estimate hΨ hQ
  refine ⟨C ^ 2 + C, by positivity, ?_⟩
  intro h hh m hm hhm hdm c hc v hv
  obtain ⟨hunit, hunitD, hinverseD⟩ := hgeometry c hc v hv
  have hinverse :
      ContDiff ℝ ∞ (Function.invFun (Ψ c)) := by
    have hfull :
        ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
          Function.invFun (Ψ c) p.2) :=
      contDiff_invFun hΨ (c := fun _ : ℝ => c)
        contDiff_const (fun _ => hc)
    exact hfull.comp
      (show ContDiff ℝ ∞ (fun w : ℝ × ℝ => ((0 : ℝ), w)) from
        contDiff_const.prodMk contDiff_id)
  have hunit_smooth :
      ContDiff ℝ ∞
        (fun w : ℝ × ℝ => sheetSpacing Ψ J (fun _ => 1) c w) := by
    have hfull :
        ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
          sheetSpacing Ψ J (fun _ => 1) c p.2) :=
      contDiff_sheetSpacing hΨ contDiff_const
        (c := fun _ : ℝ => c) contDiff_const (fun _ => hc)
    exact hfull.comp
      (show ContDiff ℝ ∞ (fun w : ℝ × ℝ => ((0 : ℝ), w)) from
        contDiff_const.prodMk contDiff_id)
  let Dq : ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fderiv ℝ (Function.invFun (Ψ c)) v)
  have hDq : ‖Dq‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC.le ?_
    intro w
    calc
      ‖Dq w‖ = ‖(fderiv ℝ (Function.invFun (Ψ c)) v w).1‖ := rfl
      _ ≤ ‖fderiv ℝ (Function.invFun (Ψ c)) v w‖ := norm_fst_le _
      _ ≤ ‖fderiv ℝ (Function.invFun (Ψ c)) v‖ * ‖w‖ :=
        (fderiv ℝ (Function.invFun (Ψ c)) v).le_opNorm w
      _ ≤ C * ‖w‖ :=
        mul_le_mul_of_nonneg_right hinverseD (norm_nonneg _)
  have hq :
      HasFDerivAt (fun w : ℝ × ℝ => (Function.invFun (Ψ c) w).1) Dq v := by
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp v
      (hinverse.differentiable (by simp) v).hasFDerivAt
  let Dh : ℝ × ℝ →L[ℝ] ℝ :=
    deriv h (Function.invFun (Ψ c) v).1 • Dq
  have hDh : ‖Dh‖ ≤ m * C := by
    dsimp only [Dh]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hdm _) hDq (norm_nonneg _) hm.le
  have hderiv_h :
      HasDerivAt h (deriv h (Function.invFun (Ψ c) v).1)
        (Function.invFun (Ψ c) v).1 :=
    (hh.differentiable (by simp) _).hasDerivAt
  have hcomp :
      HasFDerivAt
        (fun w : ℝ × ℝ => h (Function.invFun (Ψ c) w).1) Dh v :=
    hderiv_h.comp_hasFDerivAt v hq
  have hprod :
      HasFDerivAt
        (fun w : ℝ × ℝ =>
          h (Function.invFun (Ψ c) w).1 *
            sheetSpacing Ψ J (fun _ => 1) c w)
        (h (Function.invFun (Ψ c) v).1 •
            fderiv ℝ
              (fun w : ℝ × ℝ => sheetSpacing Ψ J (fun _ => 1) c w) v +
          sheetSpacing Ψ J (fun _ => 1) c v • Dh) v :=
    hcomp.mul (hunit_smooth.differentiable (by simp) v).hasFDerivAt
  have hfun :
      (fun w : ℝ × ℝ => sheetSpacing Ψ J h c w) =
        (fun w : ℝ × ℝ =>
          h (Function.invFun (Ψ c) w).1 *
            sheetSpacing Ψ J (fun _ => 1) c w) := by
    funext w
    exact sheetSpacing_eq_mul_unit c w
  have hterm₁ :
      |sheetSpacing Ψ J (fun _ => 1) c v| * ‖Dh‖ ≤ C * (m * C) :=
    mul_le_mul hunit hDh (norm_nonneg _) hC.le
  have hterm₂ :
      |h (Function.invFun (Ψ c) v).1| *
          ‖fderiv ℝ
            (fun w : ℝ × ℝ => sheetSpacing Ψ J (fun _ => 1) c w) v‖ ≤
        m * C :=
    mul_le_mul (hhm _) hunitD (norm_nonneg _) hm.le
  constructor
  · calc
      |sheetSpacing Ψ J h c v| =
          |h (Function.invFun (Ψ c) v).1| *
            |sheetSpacing Ψ J (fun _ => 1) c v| := by
        rw [sheetSpacing_eq_mul_unit, abs_mul]
      _ ≤ m * C := mul_le_mul (hhm _) hunit (abs_nonneg _) hm.le
      _ = C * m := mul_comm _ _
      _ ≤ (C ^ 2 + C) * m :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) hm.le
  · rw [hfun, hprod.fderiv]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    nlinarith [hterm₁, hterm₂]

/-- On a bounded spatial set, the shift and its spatial derivative have a common bound
uniform in the thickness and in the smooth cutoff taking values in `[0, 1]`. -/
private theorem exists_uniform_shift_estimate
    (hΨ : IsSheetFamily Ψ J) {Q : Set (ℝ × ℝ)} (hQ : Bornology.IsBounded Q) :
    ∃ A > 0, ∀ (h κ : ℝ → ℝ),
      ContDiff ℝ ∞ h → ContDiff ℝ ∞ κ →
      (∀ t, κ t ∈ Icc (0 : ℝ) 1) → ∀ m > 0,
      (∀ q, |h q| ≤ m) → (∀ q, |deriv h q| ≤ m) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Q, ∀ s ∈ Icc (-1 : ℝ) 1,
      |sheetShift Ψ J h κ τ v s| ≤ A * m ∧
      ‖fderiv ℝ (fun w : ℝ × ℝ => sheetShift Ψ J h κ τ w s) v‖ ≤ A * m := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_spacing_estimate hΨ hQ
  refine ⟨B + 1, by linarith, ?_⟩
  intro h κ hh hκ hκ1 m hm hhm hdm τ hτ v hv s hs
  have hc : ∀ t : ℝ, τ * κ t ∈ Icc (0 : ℝ) 1 := by
    intro t
    constructor
    · exact mul_nonneg hτ.1 (hκ1 t).1
    · calc
        τ * κ t ≤ τ * 1 := mul_le_mul_of_nonneg_left (hκ1 t).2 hτ.1
        _ = τ := mul_one τ
        _ ≤ 1 := hτ.2
  have hspacing :
      ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        sheetSpacing Ψ J h (τ * κ p.1) p.2) :=
    contDiff_sheetSpacing hΨ hh (contDiff_const.mul hκ) hc
  let F : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => sheetSpacing Ψ J h (τ * κ p.2) p.1 - h p.1.1
  have hF : ContDiff ℝ ∞ F := by
    dsimp only [F]
    exact (hspacing.comp (contDiff_snd.prodMk contDiff_fst)).sub
      (hh.comp contDiff_fst.fst)
  have hbase_diff :
      DifferentiableAt ℝ (fun w : ℝ × ℝ => h w.1) v :=
    (hh.comp contDiff_fst).differentiable (by simp) v
  have hbaseD :
      ‖fderiv ℝ (fun w : ℝ × ℝ => h w.1) v‖ ≤ m := by
    simpa only [one_mul] using
      (norm_fderiv_sheet_base_le (s := 1) hh hm hdm (by norm_num) v)
  have hF_bound (t : ℝ) : |F (v, t)| ≤ (B + 1) * m := by
    obtain ⟨hvalue, _⟩ :=
      hbound h hh m hm hhm hdm (τ * κ t) (hc t) v hv
    change |sheetSpacing Ψ J h (τ * κ t) v - h v.1| ≤ (B + 1) * m
    calc
      |sheetSpacing Ψ J h (τ * κ t) v - h v.1| ≤
          |sheetSpacing Ψ J h (τ * κ t) v| + |h v.1| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (sheetSpacing Ψ J h (τ * κ t) v) (-h v.1))
      _ ≤ B * m + m := add_le_add hvalue (hhm v.1)
      _ = (B + 1) * m := by ring
  have hF_derivative_bound (t : ℝ) :
      ‖ParameterIntegral.partialDerivative F (v, t)‖ ≤ (B + 1) * m := by
    obtain ⟨_, hderiv⟩ :=
      hbound h hh m hm hhm hdm (τ * κ t) (hc t) v hv
    have hfixed :
        ContDiff ℝ ∞
          (fun w : ℝ × ℝ => sheetSpacing Ψ J h (τ * κ t) w) :=
      hspacing.comp (contDiff_const.prodMk contDiff_id)
    have hdiff :
        HasFDerivAt
          (fun w : ℝ × ℝ => sheetSpacing Ψ J h (τ * κ t) w - h w.1)
          (fderiv ℝ (fun w : ℝ × ℝ => sheetSpacing Ψ J h (τ * κ t) w) v -
            fderiv ℝ (fun w : ℝ × ℝ => h w.1) v) v :=
      (hfixed.differentiable (by simp) v).hasFDerivAt.sub
        hbase_diff.hasFDerivAt
    have hD :
        ParameterIntegral.partialDerivative F (v, t) =
          fderiv ℝ (fun w : ℝ × ℝ => sheetSpacing Ψ J h (τ * κ t) w) v -
            fderiv ℝ (fun w : ℝ × ℝ => h w.1) v :=
      (ParameterIntegral.partial_hasFDerivAt hF v t).unique hdiff
    rw [hD]
    calc
      ‖fderiv ℝ (fun w : ℝ × ℝ => sheetSpacing Ψ J h (τ * κ t) w) v -
          fderiv ℝ (fun w : ℝ × ℝ => h w.1) v‖ ≤
          ‖fderiv ℝ (fun w : ℝ × ℝ => sheetSpacing Ψ J h (τ * κ t) w) v‖ +
          ‖fderiv ℝ (fun w : ℝ × ℝ => h w.1) v‖ :=
        norm_sub_le _ _
      _ ≤ B * m + m := add_le_add hderiv hbaseD
      _ = (B + 1) * m := by ring
  have hCm : 0 ≤ (B + 1) * m :=
    mul_nonneg (by linarith) hm.le
  have hlength : ((B + 1) * m) * |s - 0| ≤ (B + 1) * m := by
    simpa only [sub_zero, mul_one] using
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hCm)
  have hint_value :
      ‖∫ t in (0 : ℝ)..s, F (v, t)‖ ≤ ((B + 1) * m) * |s - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => by simpa only [Real.norm_eq_abs] using hF_bound t)
  have hint_derivative :
      ‖∫ t in (0 : ℝ)..s, ParameterIntegral.partialDerivative F (v, t)‖ ≤
        ((B + 1) * m) * |s - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => hF_derivative_bound t)
  constructor
  · simpa only [sheetShift, F, Real.norm_eq_abs] using
      (hint_value.trans hlength)
  · have hshift_deriv :
        HasFDerivAt
          (fun w : ℝ × ℝ => sheetShift Ψ J h κ τ w s)
          (∫ t in (0 : ℝ)..s, ParameterIntegral.partialDerivative F (v, t)) v := by
      simpa only [sheetShift, F] using
        (ParameterIntegral.hasFDerivAt_integral hF 0 s v)
    rw [hshift_deriv.fderiv]
    exact hint_derivative.trans hlength

/-- For places in a bounded set, spacing and its derivatives are bounded by the size of `h` and of its derivative,
with a constant that does not depend on `h` or on `κ`. So the same holds for the positions of the sheets. -/
theorem exists_bound_sheetShift (hΨ : IsSheetFamily Ψ J) {Q : Set (ℝ × ℝ)} (hQ : Bornology.IsBounded Q) :
    ∃ C > 0, ∀ (h κ χ : ℝ → ℝ) (y₀ y₁ : ℝ), IsCutoff κ χ y₀ y₁ → ContDiff ℝ ∞ h → (∀ q, 0 < h q) → ∀ m > 0,
      (∀ q, h q ≤ m) → (∀ q, |deriv h q| ≤ m) → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v ∈ Q, ∀ s ∈ Icc (-1 : ℝ) 1,
      |s * h v.1 + sheetShift Ψ J h κ τ v s| ≤ C * m ∧ |sheetShift Ψ J h κ τ v s| ≤ C * m ∧
      ‖fderiv ℝ (fun v : ℝ × ℝ => s * h v.1 + sheetShift Ψ J h κ τ v s) v‖ ≤ C * m ∧
      ‖fderiv ℝ (fun v : ℝ × ℝ => sheetShift Ψ J h κ τ v s) v‖ ≤ C * m := by
  obtain ⟨A, hA, hbound⟩ := exists_uniform_shift_estimate hΨ hQ
  refine ⟨A + 1, by linarith, ?_⟩
  intro h κ χ y₀ y₁ hκ hh hh0 m hm hhm hdm τ hτ v hv s hs
  have habs_h : ∀ q, |h q| ≤ m := by
    intro q
    simpa only [abs_of_pos (hh0 q)] using hhm q
  obtain ⟨hshift, hshiftD⟩ :=
    hbound h κ hh hκ.contDiff_core hκ.core_mem m hm habs_h hdm τ hτ v hv s hs
  have hbase : |s * h v.1| ≤ m := by
    calc
      |s * h v.1| = |s| * |h v.1| := abs_mul _ _
      _ ≤ 1 * m :=
        mul_le_mul (abs_le.mpr hs) (habs_h v.1) (abs_nonneg _) (by norm_num)
      _ = m := one_mul _
  have hbaseD :
      ‖fderiv ℝ (fun w : ℝ × ℝ => s * h w.1) v‖ ≤ m :=
    norm_fderiv_sheet_base_le hh hm hdm hs v
  have hlarge : A * m ≤ (A + 1) * m :=
    mul_le_mul_of_nonneg_right (by linarith) hm.le
  have hbase_smooth :
      ContDiff ℝ ∞ (fun w : ℝ × ℝ => s * h w.1) :=
    contDiff_const.mul (hh.comp contDiff_fst)
  have hbase_diff :
      DifferentiableAt ℝ (fun w : ℝ × ℝ => s * h w.1) v :=
    hbase_smooth.differentiable (by simp) v
  have hshift_diff :
      DifferentiableAt ℝ
        (fun w : ℝ × ℝ => sheetShift Ψ J h κ τ w s) v :=
    (contDiff_sheetShift_fixed hΨ hh hκ.contDiff_core hκ.core_mem hτ s).differentiable
      (by simp) v
  refine ⟨?_, hshift.trans hlarge, ?_, hshiftD.trans hlarge⟩
  · calc
      |s * h v.1 + sheetShift Ψ J h κ τ v s| ≤
          |s * h v.1| + |sheetShift Ψ J h κ τ v s| :=
        abs_add_le _ _
      _ ≤ m + A * m := add_le_add hbase hshift
      _ = (A + 1) * m := by ring
  · have hsum :
        HasFDerivAt
          (fun w : ℝ × ℝ => s * h w.1 + sheetShift Ψ J h κ τ w s)
          (fderiv ℝ (fun w : ℝ × ℝ => s * h w.1) v +
            fderiv ℝ (fun w : ℝ × ℝ => sheetShift Ψ J h κ τ w s) v) v :=
      hbase_diff.hasFDerivAt.add hshift_diff.hasFDerivAt
    rw [hsum.fderiv]
    calc
      ‖fderiv ℝ (fun w : ℝ × ℝ => s * h w.1) v +
          fderiv ℝ (fun w : ℝ × ℝ => sheetShift Ψ J h κ τ w s) v‖ ≤
          ‖fderiv ℝ (fun w : ℝ × ℝ => s * h w.1) v‖ +
          ‖fderiv ℝ (fun w : ℝ × ℝ => sheetShift Ψ J h κ τ w s) v‖ :=
        norm_add_le _ _
      _ ≤ m + A * m := add_le_add hbaseD hshiftD
      _ = (A + 1) * m := by ring

end PlasmaEnergy
