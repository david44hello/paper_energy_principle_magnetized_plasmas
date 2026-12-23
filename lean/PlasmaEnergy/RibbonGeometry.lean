-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.RibbonSmooth

public section

/-!
# The geometry of the ribbon map
-/

open scoped ContDiff Topology
open Set

namespace PlasmaEnergy

variable {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ : ℝ}

/-- At parameter zero the spacing is the original height. -/
private theorem sheetSpacing_zero_param (hΨ : IsSheetFamily Ψ J) (v : ℝ × ℝ) :
    sheetSpacing Ψ J h 0 v = h v.1 := by
  have hz : Ψ 0 = (id : (ℝ × ℝ) → ℝ × ℝ) := funext hΨ.zero
  have hi : Function.invFun (Ψ 0) v = v := by
    simpa only [hΨ.zero] using
      hΨ.invFun_apply (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from
        ⟨le_rfl, zero_le_one⟩) v
  have hd : (fderiv ℝ (Ψ 0) v).det = 1 := by
    rw [hz, det_plane]
    norm_num
  simp only [sheetSpacing, hi, zero_mul, add_zero, mul_one, hd, div_one]

/-- Extending an integral beyond one does not change it when the integrand vanishes there. -/
private theorem integral_eq_at_one_of_vanish (g : ℝ → ℝ) {s : ℝ}
    (hs : 1 ≤ s) (hg : ∀ t, 1 ≤ t → g t = 0) :
    (∫ t in (0 : ℝ)..s, g t) = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le (zero_le_one.trans hs),
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  have hind :
      (Ioc (0 : ℝ) s).indicator g = (Ioc (0 : ℝ) 1).indicator g := by
    funext t
    by_cases ht : t ≤ 1
    · have hts : t ≤ s := ht.trans hs
      simp [Set.indicator_apply, Set.mem_Ioc, ht, hts]
    · have hgt : g t = 0 := hg t (le_of_lt (lt_of_not_ge ht))
      simp [Set.indicator_apply, hgt]
  calc
    (∫ t in Ioc (0 : ℝ) s, g t) =
        ∫ t : ℝ, (Ioc (0 : ℝ) s).indicator g t :=
      (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    _ = ∫ t : ℝ, (Ioc (0 : ℝ) 1).indicator g t := by rw [hind]
    _ = ∫ t in Ioc (0 : ℝ) 1, g t :=
      MeasureTheory.integral_indicator measurableSet_Ioc

/-- Above the outermost sheet the shift is constant in the sheet coordinate. -/
private theorem sheetShift_eq_at_one (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₀ y₁) (τ : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : 1 ≤ s) :
    sheetShift Ψ J h κ τ v s = sheetShift Ψ J h κ τ v 1 := by
  unfold sheetShift
  apply integral_eq_at_one_of_vanish _ hs
  intro t ht
  simp only [hκ.core_zero t (ht.trans (le_abs_self t)), mul_zero,
    sheetSpacing_zero_param hΨ, sub_self]

/-- The primitive based at zero of an even function is odd. -/
private theorem integral_even_neg (g : ℝ → ℝ) (hg : ∀ t, g (-t) = g t) (s : ℝ) :
    (∫ t in (0 : ℝ)..(-s), g t) = -(∫ t in (0 : ℝ)..s, g t) := by
  have hchange :
      (∫ t in (0 : ℝ)..s, g (-t)) =
        ∫ t in (-s)..(-(0 : ℝ)), g t :=
    intervalIntegral.integral_comp_neg g
  simp only [neg_zero, hg] at hchange
  have hreverse :
      (∫ t in (-s)..(0 : ℝ), g t) = -(∫ t in (0 : ℝ)..(-s), g t) := by
    rw [intervalIntegral.integral_symm]
  linarith only [hchange, hreverse]

/-- The sheet shift is odd in the sheet coordinate. -/
private theorem sheetShift_neg (hκ : IsCutoff κ χ y₀ y₁)
    (τ : ℝ) (v : ℝ × ℝ) (s : ℝ) :
    sheetShift Ψ J h κ τ v (-s) = -sheetShift Ψ J h κ τ v s := by
  unfold sheetShift
  apply integral_even_neg
  intro t
  rw [hκ.core_even]

/-- Above the ribbon the plasma moves in the direction `y` only. -/
theorem ribbon_above (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh0 : ∀ q, 0 < h q) {τ : ℝ}
    {u : ℝ × ℝ} {y : ℝ} (hy : h u.1 ≤ y) :
    ribbon Ψ J h κ χ τ (u, y) = (u, y + χ y * outerShift Ψ J h κ τ u) := by
  have hs : 1 ≤ y / h u.1 :=
    (le_div_iff₀ (hh0 u.1)).2 (by simpa only [one_mul] using hy)
  have hk : κ (y / h u.1) = 0 :=
    hκ.core_zero _ (hs.trans (le_abs_self _))
  have hsy : y / h u.1 * h u.1 = y :=
    div_mul_cancel₀ y (ne_of_gt (hh0 u.1))
  simp only [ribbon, hk, mul_zero, hΨ.zero, hsy, outerShift,
    sheetShift_eq_at_one hΨ hκ τ u hs]

/-- The map is odd in `y`. -/
theorem ribbon_neg (hκ : IsCutoff κ χ y₀ y₁) (τ : ℝ) (u : ℝ × ℝ) (y : ℝ) :
    ribbon Ψ J h κ χ τ (u, -y)
      = ((ribbon Ψ J h κ χ τ (u, y)).1, -(ribbon Ψ J h κ χ τ (u, y)).2) := by
  simp only [ribbon, neg_div, hκ.core_even, neg_mul, hκ.outer_even,
    sheetShift_neg hκ, mul_neg, ← neg_add]

/-- The determinant on the product of a plane and a line, expanded in its three coordinate columns. -/
theorem det_plane_real (L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ) :
    L.det =
      (L ((1, 0), 0)).1.1 * (L ((0, 1), 0)).1.2 * (L ((0, 0), 1)).2
      - (L ((1, 0), 0)).1.1 * (L ((0, 0), 1)).1.2 * (L ((0, 1), 0)).2
      - (L ((0, 1), 0)).1.1 * (L ((1, 0), 0)).1.2 * (L ((0, 0), 1)).2
      + (L ((0, 1), 0)).1.1 * (L ((0, 0), 1)).1.2 * (L ((1, 0), 0)).2
      + (L ((0, 0), 1)).1.1 * (L ((1, 0), 0)).1.2 * (L ((0, 1), 0)).2
      - (L ((0, 0), 1)).1.1 * (L ((0, 1), 0)).1.2 * (L ((1, 0), 0)).2 := by
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1.1, p.1.2, p.2]
      invFun := fun x => ((x 0, x 1), x 2)
      left_inv := by
        rintro ⟨⟨a, b⟩, c⟩
        rfl
      right_inv := by
        intro x
        funext i
        fin_cases i <;> rfl
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro r x
        funext i
        fin_cases i <;> rfl }
  let b : Module.Basis (Fin 3) ℝ ((ℝ × ℝ) × ℝ) :=
    (Pi.basisFun ℝ (Fin 3)).map e.symm
  have hb (p : (ℝ × ℝ) × ℝ) (i : Fin 3) :
      b.repr p i = ![p.1.1, p.1.2, p.2] i := by
    rfl
  have hb0 : b 0 = ((1, 0), 0) := by
    simp [b, e, Pi.basisFun_apply]
  have hb1 : b 1 = ((0, 1), 0) := by
    simp [b, e, Pi.basisFun_apply]
  have hb2 : b 2 = ((0, 0), 1) := by
    simp [b, e, Pi.basisFun_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hb, hb0, hb1, hb2] <;> ring

/-- A linear map fixing the plane coordinate has determinant equal to its vertical entry. -/
theorem det_plane_real_of_fst
    (L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ)
    (hL : ∀ p, (L p).1 = p.1) :
    L.det = (L ((0, 0), 1)).2 := by
  simp [det_plane_real, hL]

/-- A linear map fixing the line coordinate has determinant equal to its plane block. -/
theorem det_plane_real_of_snd
    (L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ)
    (K : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hL : ∀ p, (L p).2 = p.2)
    (hK : ∀ w, (L (w, 0)).1 = K w) :
    L.det = K.det := by
  simp [det_plane_real, det_plane, hL, hK]

/-- The normalization `A(u,y) = (u,y/h(u.1))` has determinant `1/h(u.1)`. -/
theorem ribbon_normalize_derivative (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) (u : ℝ × ℝ) (y : ℝ) :
    DifferentiableAt ℝ
        (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / h p.1.1)) (u, y) ∧
      (fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / h p.1.1)) (u, y)).det
        = 1 / h u.1 := by
  let P : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let Y : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let Q : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ
  have hP : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1) P (u, y) :=
    P.hasFDerivAt
  have hY : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.2) Y (u, y) :=
    Y.hasFDerivAt
  have hQ : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1.1) (Q.comp P) (u, y) :=
    Q.hasFDerivAt.comp (u, y) hP
  have hH : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => h p.1.1)
      ((fderiv ℝ h u.1).comp (Q.comp P)) (u, y) :=
    (hh.differentiable (by simp) u.1).hasFDerivAt.comp (u, y) hQ
  have hI :=
    (hasDerivAt_inv (ne_of_gt (hh0 u.1))).comp_hasFDerivAt (u, y) hH
  have hA := hP.prodMk (hY.mul hI)
  change HasFDerivAt (𝕜 := ℝ)
    (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / h p.1.1)) _ (u, y) at hA
  refine ⟨hA.differentiableAt, ?_⟩
  rw [hA.fderiv]
  rw [det_plane_real_of_fst _ (by intro p; rfl)]
  simp [P, Y, Q, ContinuousLinearMap.comp_apply, smul_eq_mul] <;>
    field_simp [ne_of_gt (hh0 u.1)] <;> ring

/-- The transport `Φ(u,s) = (Ψ(τκ(s))u,s)` has the determinant of its plane map. -/
theorem ribbon_transport_derivative (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₀ y₁) (τ : ℝ) (u : ℝ × ℝ) (s : ℝ) :
    DifferentiableAt ℝ
        (fun p : (ℝ × ℝ) × ℝ => (Ψ (τ * κ p.2) p.1, p.2)) (u, s) ∧
      (fderiv ℝ
        (fun p : (ℝ × ℝ) × ℝ => (Ψ (τ * κ p.2) p.1, p.2)) (u, s)).det
        = (fderiv ℝ (Ψ (τ * κ s)) u).det := by
  let P : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let Y : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let D : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Ψ q.1 q.2) (τ * κ s, u)
  have hP : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1) P (u, s) :=
    P.hasFDerivAt
  have hY : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.2) Y (u, s) :=
    Y.hasFDerivAt
  have hk :=
    ((hκ.contDiff_core.differentiable (by simp) s).hasFDerivAt.comp
      (u, s) hY).const_mul τ
  have hD : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => Ψ q.1 q.2) D
      (τ * κ s, u) :=
    (hΨ.contDiff.differentiable (by simp) (τ * κ s, u)).hasFDerivAt
  have hT := (hD.comp (u, s) (hk.prodMk hP)).prodMk hY
  change HasFDerivAt (𝕜 := ℝ)
    (fun p : (ℝ × ℝ) × ℝ => (Ψ (τ * κ p.2) p.1, p.2)) _ (u, s) at hT
  have hconst : HasFDerivAt (fun _ : ℝ × ℝ => τ * κ s) 0 u :=
    hasFDerivAt_const (𝕜 := ℝ) _ _
  have hId : HasFDerivAt (fun w : ℝ × ℝ => w)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) u :=
    hasFDerivAt_id u
  have hplane := hD.comp u (hconst.prodMk hId)
  change HasFDerivAt (𝕜 := ℝ) (Ψ (τ * κ s)) _ u at hplane
  refine ⟨hT.differentiableAt, ?_⟩
  rw [hT.fderiv]
  apply det_plane_real_of_snd _ (fderiv ℝ (Ψ (τ * κ s)) u)
  · intro p
    rfl
  · intro w
    rw [hplane.fderiv]
    simp [P, Y, ContinuousLinearMap.comp_apply]

/-- For a fixed admissible parameter, the shift is smooth in the place and the sheet. -/
private theorem contDiff_sheetShift_fixed_parameter (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => sheetShift Ψ J h κ τ p.1 p.2 := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => τ * κ t) :=
    contDiff_const.mul hκ.contDiff_core
  have hc1 (t : ℝ) : τ * κ t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hτ.1 (hκ.core_mem t).1
    · calc
        τ * κ t ≤ 1 * κ t :=
          mul_le_mul_of_nonneg_right hτ.2 (hκ.core_mem t).1
        _ ≤ 1 := by simpa only [one_mul] using (hκ.core_mem t).2
  have hspacing :
      ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
        sheetSpacing Ψ J h (τ * κ p.1) p.2 :=
    contDiff_sheetSpacing hΨ hh hc hc1
  have hintegrand :
      ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
        sheetSpacing Ψ J h (τ * κ p.2) p.1 - h p.1.1 :=
    (hspacing.comp (contDiff_snd.prodMk contDiff_fst)).sub
      (hh.comp (contDiff_fst.comp contDiff_fst))
  simpa only [sheetShift] using
    ParameterIntegral.contDiff_primitive hintegrand

/-- The derivative of the vertical component along a vertical line is its vertical matrix entry. -/
private theorem hasDerivAt_vertical_component
    {F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    {L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ}
    {v : ℝ × ℝ} {s : ℝ} (hF : HasFDerivAt F L (v, s)) :
    HasDerivAt (fun t : ℝ => (F (v, t)).2) (L ((0, 0), 1)).2 s := by
  have hline : HasDerivAt (fun t : ℝ => (v, t)) ((0, 0), 1) s := by
    exact ((hasDerivAt_const s v.1).prodMk
      (hasDerivAt_const s v.2)).prodMk (hasDerivAt_id s)
  first
  | solve
    | simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.snd_apply] using
        hF.snd.comp_hasDerivAt s hline
    | convert! hF.snd.comp_hasDerivAt s hline using 1 <;>
        first
        | rfl
        | (ext <;> simp [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.snd_apply, smul_eq_mul])
    | have hc : HasDerivAt (fun t : ℝ => F (v, t)) (L ((0, 0), 1)) s := by
        simpa only [Function.comp_def] using hF.comp_hasDerivAt s hline
      convert! hc.snd using 1 <;>
        first
        | rfl
        | (ext <;> simp [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.snd_apply, smul_eq_mul])

/-- In the core, reconstruction of the vertical coordinate has determinant equal to the sheet spacing. -/
theorem ribbon_reconstruct_derivative (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) (hhy : ∀ q, h q < y₀)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) (s : ℝ)
    (hs : |s| ≤ 1) :
    DifferentiableAt ℝ
        (fun p : (ℝ × ℝ) × ℝ =>
          (p.1, p.2 * h p.1.1 +
            χ (p.2 * h p.1.1) * sheetShift Ψ J h κ τ p.1 p.2)) (v, s) ∧
      (fderiv ℝ
        (fun p : (ℝ × ℝ) × ℝ =>
          (p.1, p.2 * h p.1.1 +
            χ (p.2 * h p.1.1) * sheetShift Ψ J h κ τ p.1 p.2)) (v, s)).det
        = sheetSpacing Ψ J h (τ * κ s) v := by
  have hheight :
      ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => p.2 * h p.1.1 :=
    contDiff_snd.mul (hh.comp (contDiff_fst.comp contDiff_fst))
  have hshift :
      ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
        sheetShift Ψ J h κ τ p.1 p.2 :=
    contDiff_sheetShift_fixed_parameter hΨ hκ hh hτ
  have hM :
      ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
        (p.1, p.2 * h p.1.1 +
          χ (p.2 * h p.1.1) * sheetShift Ψ J h κ τ p.1 p.2) :=
    contDiff_fst.prodMk
      (hheight.add ((hκ.contDiff_outer.comp hheight).mul hshift))
  let M : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (p.1, p.2 * h p.1.1 +
      χ (p.2 * h p.1.1) * sheetShift Ψ J h κ τ p.1 p.2)
  let L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    fderiv ℝ M (v, s)
  have hD : HasFDerivAt M L (v, s) :=
    (hM.differentiable (by simp) (v, s)).hasFDerivAt
  refine ⟨hD.differentiableAt, ?_⟩
  change L.det = _
  have hfst : ∀ p, (L p).1 = p.1 := by
    have heq :
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp L =
          ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
      hD.fst.unique (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
    intro p
    exact DFunLike.congr_fun heq p
  rw [det_plane_real_of_fst L hfst]
  have hvertical :
      HasDerivAt
        (fun t : ℝ => t * h v.1 +
          χ (t * h v.1) * sheetShift Ψ J h κ τ v t)
        (L ((0, 0), 1)).2 s := by
    simpa only [M] using hasDerivAt_vertical_component hD
  have hc : ContDiff ℝ ∞ (fun t : ℝ => τ * κ t) :=
    contDiff_const.mul hκ.contDiff_core
  have hc1 (t : ℝ) : τ * κ t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hτ.1 (hκ.core_mem t).1
    · calc
        τ * κ t ≤ 1 * κ t :=
          mul_le_mul_of_nonneg_right hτ.2 (hκ.core_mem t).1
        _ ≤ 1 := by simpa only [one_mul] using (hκ.core_mem t).2
  let g : ℝ → ℝ :=
    fun t => sheetSpacing Ψ J h (τ * κ t) v - h v.1
  have hg : Continuous g := by
    have hspacing :
        ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
          sheetSpacing Ψ J h (τ * κ p.1) p.2 :=
      contDiff_sheetSpacing hΨ hh hc hc1
    have hp : ContDiff ℝ ∞ (fun t : ℝ => (t, v)) :=
      contDiff_id.prodMk contDiff_const
    simpa only [g, Function.comp_def] using
      ((hspacing.comp hp).sub
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => h v.1))).continuous
  have hprimitive :
      HasDerivAt (fun t : ℝ => sheetShift Ψ J h κ τ v t) (g s) s := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s))
      hg.continuousAt
  have hbound : |s * h v.1| < y₀ := by
    calc
      |s * h v.1| = |s| * h v.1 := by
        rw [abs_mul, abs_of_pos (hh0 v.1)]
      _ ≤ 1 * h v.1 :=
        mul_le_mul_of_nonneg_right hs (le_of_lt (hh0 v.1))
      _ < y₀ := by simpa only [one_mul] using hhy v.1
  have hlocal : ∀ᶠ t in 𝓝 s, χ (t * h v.1) = 1 := by
    have hcont : Continuous (fun t : ℝ => |t * h v.1|) :=
      (continuous_id.mul continuous_const).abs
    have hevent : ∀ᶠ t in 𝓝 s, |t * h v.1| < y₀ :=
      hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hbound)
    filter_upwards [hevent] with t ht
    exact hκ.outer_one _ ht.le
  have hbase :
      HasDerivAt
        (fun t : ℝ => t * h v.1 + sheetShift Ψ J h κ τ v t)
        (sheetSpacing Ψ J h (τ * κ s) v) s := by
    have hlinear : HasDerivAt (fun t : ℝ => t * h v.1) (h v.1) s := by
      simpa [mul_comm] using (hasDerivAt_id s).mul_const (h v.1)
    have hsum :
        HasDerivAt
          (fun t : ℝ => t * h v.1 + sheetShift Ψ J h κ τ v t)
          (h v.1 + g s) s :=
      hlinear.add hprimitive
    have hcancel :
        h v.1 + g s = sheetSpacing Ψ J h (τ * κ s) v := by
      dsimp [g]
      ring
    rw [hcancel] at hsum
    exact hsum
  have hresult :
      HasDerivAt
        (fun t : ℝ => t * h v.1 +
          χ (t * h v.1) * sheetShift Ψ J h κ τ v t)
        (sheetSpacing Ψ J h (τ * κ s) v) s := by
    apply hbase.congr_of_eventuallyEq
    filter_upwards [hlocal] with t ht
    simp only [ht, one_mul]
  exact hvertical.unique hresult

/-- In the ribbon the volume changes by the prescribed factor. -/
theorem ribbon_det_core (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) (hhy : ∀ q, h q < y₀) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ} {y : ℝ}
    (hy : |y| ≤ h u.1) :
    (fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y)).det = 1 + τ * κ (y / h u.1) * (J u.2 - 1) := by
  let s : ℝ := y / h u.1
  let c : ℝ := τ * κ s
  let v : ℝ × ℝ := Ψ c u
  let A : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (p.1, p.2 / h p.1.1)
  let F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (Ψ (τ * κ p.2) p.1, p.2)
  let M : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (p.1, p.2 * h p.1.1 +
      χ (p.2 * h p.1.1) * sheetShift Ψ J h κ τ p.1 p.2)
  have hs : |s| ≤ 1 := by
    dsimp [s]
    rw [abs_div, abs_of_pos (hh0 u.1)]
    exact (div_le_iff₀ (hh0 u.1)).2 (by simpa only [one_mul] using hy)
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hτ.1 (hκ.core_mem s).1
    · calc
        c = τ * κ s := rfl
        _ ≤ 1 * κ s :=
          mul_le_mul_of_nonneg_right hτ.2 (hκ.core_mem s).1
        _ ≤ 1 := by simpa only [one_mul] using (hκ.core_mem s).2
  have hA : DifferentiableAt ℝ A (u, y) ∧
      (fderiv ℝ A (u, y)).det = 1 / h u.1 :=
    ribbon_normalize_derivative hh hh0 u y
  have hF : DifferentiableAt ℝ F (A (u, y)) ∧
      (fderiv ℝ F (A (u, y))).det = (fderiv ℝ (Ψ c) u).det :=
    ribbon_transport_derivative hΨ hκ τ u s
  have hM : DifferentiableAt ℝ M (F (A (u, y))) ∧
      (fderiv ℝ M (F (A (u, y)))).det = sheetSpacing Ψ J h c v :=
    ribbon_reconstruct_derivative hΨ hκ hh hh0 hhy hτ v s hs
  have hspacing :
      sheetSpacing Ψ J h c v =
        h u.1 * (1 + c * (J u.2 - 1)) / (fderiv ℝ (Ψ c) u).det := by
    simp only [sheetSpacing, v, hΨ.invFun_apply hc]
  have hd :
      fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y) =
        (fderiv ℝ M (F (A (u, y)))).comp
          ((fderiv ℝ F (A (u, y))).comp (fderiv ℝ A (u, y))) := by
    change fderiv ℝ (M ∘ (F ∘ A)) (u, y) = _
    rw [fderiv_comp (u, y) hM.1 (hF.1.comp (u, y) hA.1),
      fderiv_comp (u, y) hF.1 hA.1]
    rfl
  rw [hd]
  change
    ((fderiv ℝ M (F (A (u, y)))).toLinearMap.comp
      ((fderiv ℝ F (A (u, y))).toLinearMap.comp
        (fderiv ℝ A (u, y)).toLinearMap)).det = _
  rw [LinearMap.det_comp, LinearMap.det_comp]
  change
    (fderiv ℝ M (F (A (u, y)))).det *
        ((fderiv ℝ F (A (u, y))).det * (fderiv ℝ A (u, y)).det)
      = 1 + c * (J u.2 - 1)
  rw [hM.2, hF.2, hA.2, hspacing]
  field_simp [ne_of_gt (hh0 u.1), ne_of_gt (hΨ.det_pos c hc u)] <;> ring

end PlasmaEnergy
