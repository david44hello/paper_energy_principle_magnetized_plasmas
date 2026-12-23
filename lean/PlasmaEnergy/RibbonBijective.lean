-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.RibbonGeometry

public section

/-!
# The ribbon map is one-to-one and onto
-/

open scoped ContDiff Topology
open Set

namespace PlasmaEnergy

variable {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ : ℝ}

private noncomputable def ribbonHeight
    (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J h κ χ : ℝ → ℝ)
    (τ : ℝ) (v : ℝ × ℝ) (s : ℝ) : ℝ :=
  s * h v.1 + χ (s * h v.1) * sheetShift Ψ J h κ τ v s

private theorem cutoff_parameter_mem (hκ : IsCutoff κ χ y₀ y₁)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    τ * κ s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact mul_nonneg hτ.1 (hκ.core_mem s).1
  · calc
      τ * κ s ≤ 1 * κ s :=
        mul_le_mul_of_nonneg_right hτ.2 (hκ.core_mem s).1
      _ ≤ 1 := by simpa only [one_mul] using (hκ.core_mem s).2

private theorem transition_preimage {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ r : ℝ, Real.smoothTransition r = τ := by
  have hmem :
      τ ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) := by
    simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using hτ
  obtain ⟨r, _, hr⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      Real.smoothTransition.continuous.continuousOn hmem
  exact ⟨r, hr⟩

private theorem ribbonHeight_contDiff
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh : ContDiff ℝ ∞ h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (ribbonHeight Ψ J h κ χ τ v) := by
  obtain ⟨r, hr⟩ := transition_preimage hτ
  rw [← hr]
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => s * h v.1) :=
    contDiff_id.mul contDiff_const
  have hpair : ContDiff ℝ ∞ (fun s : ℝ => ((r, v), s)) :=
    contDiff_const.prodMk contDiff_id
  have hshift : ContDiff ℝ ∞
      (fun s : ℝ => sheetShift Ψ J h κ (Real.smoothTransition r) v s) :=
    (contDiff_sheetShift hΨ hκ hh).comp hpair
  change ContDiff ℝ ∞
    (fun s : ℝ =>
      s * h v.1 +
        χ (s * h v.1) * sheetShift Ψ J h κ (Real.smoothTransition r) v s)
  exact hlin.add ((hκ.contDiff_outer.comp hlin).mul hshift)

/-- Outside the moving sheets, the planar component is unchanged. -/
private theorem ribbon_outer_sheet
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh0 : ∀ q, 0 < h q) (τ : ℝ) (v : ℝ × ℝ)
    {s : ℝ} (hs : 1 ≤ |s|) :
    ribbon Ψ J h κ χ τ (v, s * h v.1) =
      (v, ribbonHeight Ψ J h κ χ τ v s) := by
  have hn : h v.1 ≠ 0 := ne_of_gt (hh0 v.1)
  have hnorm : s * h v.1 / h v.1 = s := by
    simp [hn]
  have hc : κ s = 0 := hκ.core_zero s hs
  simp only [ribbon, hnorm, hc, mul_zero, hΨ.zero, ribbonHeight]

/-- On the upper tail, the height is a cut-off displacement of the original height. -/
private theorem ribbonHeight_eq_above
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh0 : ∀ q, 0 < h q) (τ : ℝ) (v : ℝ × ℝ)
    {s : ℝ} (hs : 1 ≤ s) :
    ribbonHeight Ψ J h κ χ τ v s =
      s * h v.1 + χ (s * h v.1) * outerShift Ψ J h κ τ v := by
  have hsabs : 1 ≤ |s| := le_trans hs (le_abs_self s)
  have hy : h v.1 ≤ s * h v.1 := by
    nlinarith [hh0 v.1]
  have he := ribbon_above hΨ hκ hh0 (τ := τ) (u := v) hy
  rw [ribbon_outer_sheet hΨ hκ hh0 τ v hsabs] at he
  exact congrArg Prod.snd he

/-- On the lower tail, the displacement has the opposite sign. -/
private theorem ribbonHeight_eq_below
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh0 : ∀ q, 0 < h q) (τ : ℝ) (v : ℝ × ℝ)
    {s : ℝ} (hs : s ≤ -1) :
    ribbonHeight Ψ J h κ χ τ v s =
      s * h v.1 - χ (s * h v.1) * outerShift Ψ J h κ τ v := by
  have hneg : 1 ≤ -s := by
    linarith
  have hsabs : 1 ≤ |s| := le_trans hneg (neg_le_abs s)
  have hsnegabs : 1 ≤ |-s| := le_trans hneg (le_abs_self (-s))
  have hodd := congrArg Prod.snd
    (ribbon_neg (Ψ := Ψ) (J := J) (h := h) hκ τ v ((-s) * h v.1))
  rw [show -((-s) * h v.1) = s * h v.1 by ring,
    ribbon_outer_sheet hΨ hκ hh0 τ v hsabs,
    ribbon_outer_sheet hΨ hκ hh0 τ v hsnegabs] at hodd
  change ribbonHeight Ψ J h κ χ τ v s =
    -ribbonHeight Ψ J h κ χ τ v (-s) at hodd
  rw [hodd, ribbonHeight_eq_above hΨ hκ hh0 τ v hneg]
  simp only [neg_mul, hκ.outer_even]
  ring

/-- A continuous height map is onto because its two tails agree with a positive linear map. -/
private theorem ribbonHeight_surjective
    (hκ : IsCutoff κ χ y₀ y₁) (hh0 : ∀ q, 0 < h q)
    {τ : ℝ} (v : ℝ × ℝ)
    (hcont : Continuous (ribbonHeight Ψ J h κ χ τ v)) :
    Function.Surjective (ribbonHeight Ψ J h κ χ τ v) := by
  intro z
  let R : ℝ := |z| + |y₁| + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hyR : y₁ ≤ R := by
    dsimp [R]
    have hyabs := le_abs_self y₁
    have hzabs := abs_nonneg z
    linarith
  have hzR : |z| ≤ R := by
    dsimp [R]
    have hyabs := abs_nonneg y₁
    linarith
  have hn : h v.1 ≠ 0 := ne_of_gt (hh0 v.1)
  have hminus : ribbonHeight Ψ J h κ χ τ v (-R / h v.1) = -R := by
    have hχ : χ (-R) = 0 := hκ.outer_zero (-R) (by
      simpa only [abs_neg, abs_of_pos hR] using hyR)
    have hprod : (-R / h v.1) * h v.1 = -R :=
      div_mul_cancel₀ (-R) hn
    simp only [ribbonHeight, hprod, hχ, zero_mul, add_zero]
  have hplus : ribbonHeight Ψ J h κ χ τ v (R / h v.1) = R := by
    have hχ : χ R = 0 := hκ.outer_zero R (by
      simpa only [abs_of_pos hR] using hyR)
    have hprod : (R / h v.1) * h v.1 = R :=
      div_mul_cancel₀ R hn
    simp only [ribbonHeight, hprod, hχ, zero_mul, add_zero]
  have hab : -R / h v.1 ≤ R / h v.1 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt (hh0 v.1))
  have hzmem :
      z ∈ Icc
        (ribbonHeight Ψ J h κ χ τ v (-R / h v.1))
        (ribbonHeight Ψ J h κ χ τ v (R / h v.1)) := by
    rw [hminus, hplus]
    constructor
    · have hzlower := neg_abs_le z
      linarith
    · exact le_trans (le_abs_self z) hzR
  obtain ⟨s, _, hs⟩ :=
    intermediate_value_Icc hab hcont.continuousOn hzmem
  exact ⟨s, hs⟩

/-- Normalizing the sheet coordinate, moving each sheet, and changing its height
are bijections whenever every height map is a bijection. -/
private theorem ribbon_bijective_of_height_bijective
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh0 : ∀ q, 0 < h q) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hN : ∀ v, Function.Bijective (ribbonHeight Ψ J h κ χ τ v)) :
    Function.Bijective (ribbon Ψ J h κ χ τ) := by
  let A : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (p.1, p.2 / h p.1.1)
  let Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (Ψ (τ * κ p.2) p.1, p.2)
  let M : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => (p.1, ribbonHeight Ψ J h κ χ τ p.1 p.2)
  have hA : Function.Bijective A := by
    constructor
    · rintro ⟨u, y⟩ ⟨v, z⟩ hp
      have huv : u = v := congrArg Prod.fst hp
      subst v
      have hyz : y / h u.1 = z / h u.1 := congrArg Prod.snd hp
      have hn : h u.1 ≠ 0 := ne_of_gt (hh0 u.1)
      have hyz' : y = z := by
        calc
          y = (y / h u.1) * h u.1 := (div_mul_cancel₀ y hn).symm
          _ = (z / h u.1) * h u.1 :=
            congrArg (fun t : ℝ => t * h u.1) hyz
          _ = z := div_mul_cancel₀ z hn
      exact Prod.ext rfl hyz'
    · rintro ⟨u, s⟩
      refine ⟨(u, s * h u.1), ?_⟩
      change (u, (s * h u.1) / h u.1) = (u, s)
      simp [ne_of_gt (hh0 u.1)]
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨u, s⟩ ⟨v, t⟩ hp
      have hst : s = t := congrArg Prod.snd hp
      subst t
      have huv : u = v :=
        (hΨ.bijective (τ * κ s) (cutoff_parameter_mem hκ hτ s)).1
          (congrArg Prod.fst hp)
      exact Prod.ext huv rfl
    · rintro ⟨v, s⟩
      obtain ⟨u, hu⟩ :=
        (hΨ.bijective (τ * κ s) (cutoff_parameter_mem hκ hτ s)).2 v
      exact ⟨(u, s), Prod.ext hu rfl⟩
  have hM : Function.Bijective M := by
    constructor
    · rintro ⟨v, s⟩ ⟨w, t⟩ hp
      have hvw : v = w := congrArg Prod.fst hp
      subst w
      have hst : s = t := (hN v).1 (congrArg Prod.snd hp)
      exact Prod.ext rfl hst
    · rintro ⟨v, z⟩
      obtain ⟨s, hs⟩ := (hN v).2 z
      exact ⟨(v, s), Prod.ext rfl hs⟩
  change Function.Bijective (M ∘ Φ ∘ A)
  exact hM.comp (hΦ.comp hA)

private theorem ribbon_det_pos_core
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ q, 0 < h q)
    (hhy : ∀ q, h q < y₀) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {u : ℝ × ℝ} {y : ℝ} (hy : |y| ≤ h u.1) :
    0 < (fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y)).det := by
  rw [ribbon_det_core hΨ hκ hh hh0 hhy hτ hy]
  have hc := cutoff_parameter_mem hκ hτ (y / h u.1)
  have hJ := hΨ.jacobian_pos u.2
  by_cases hc0 : τ * κ (y / h u.1) = 0
  · rw [hc0]
    norm_num
  · have hcpos : 0 < τ * κ (y / h u.1) :=
      lt_of_le_of_ne hc.1 (Ne.symm hc0)
    have hp : 0 < (τ * κ (y / h u.1)) * J u.2 :=
      mul_pos hcpos hJ
    nlinarith [hc.2]

/-- The derivative of the shift is the difference between the new and old spacings. -/
private theorem sheetShift_hasDerivAt
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh : ContDiff ℝ ∞ h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (sheetShift Ψ J h κ τ v)
      (sheetSpacing Ψ J h (τ * κ s) v - h v.1) s := by
  have hcont : Continuous
      (fun t : ℝ => sheetSpacing Ψ J h (τ * κ t) v - h v.1) := by
    obtain ⟨r, hr⟩ := transition_preimage hτ
    rw [← hr]
    have hpair : ContDiff ℝ ∞ (fun t : ℝ => ((r, v), t)) :=
      contDiff_const.prodMk contDiff_id
    exact ((contDiff_shift_integrand hΨ hκ hh).comp hpair).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 s)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

/-- The height increases strictly with the sheet coordinate. -/
private theorem ribbonHeight_strictMono
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ q, 0 < h q)
    (hhy : ∀ q, h q < y₀) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ u y, |deriv χ y| * |outerShift Ψ J h κ τ u| < 1)
    (v : ℝ × ℝ) :
    StrictMono (ribbonHeight Ψ J h κ χ τ v) := by
  apply strictMono_of_deriv_pos
  intro s
  have hlin : HasDerivAt (fun t : ℝ => t * h v.1) (h v.1) s := by
    convert! (hasDerivAt_id s).mul_const (h v.1) using 1 <;> simp
  by_cases hs : |s| ≤ 1
  · have hy : |s * h v.1| < y₀ := by
      calc
        |s * h v.1| = |s| * h v.1 := by
          rw [abs_mul, abs_of_pos (hh0 v.1)]
        _ ≤ 1 * h v.1 :=
          mul_le_mul_of_nonneg_right hs (le_of_lt (hh0 v.1))
        _ < y₀ := by simpa only [one_mul] using hhy v.1
    have hmul : Continuous (fun t : ℝ => t * h v.1) :=
      continuous_id.mul continuous_const
    have hnear : ∀ᶠ t : ℝ in 𝓝 s, |t * h v.1| < y₀ :=
      (isOpen_lt hmul.abs continuous_const).mem_nhds hy
    have heq :
        ribbonHeight Ψ J h κ χ τ v =ᶠ[𝓝 s]
          (fun t : ℝ => t * h v.1 + sheetShift Ψ J h κ τ v t) := by
      filter_upwards [hnear] with t ht
      simp only [ribbonHeight, hκ.outer_one (t * h v.1) ht.le, one_mul]
    have hd :
        HasDerivAt (ribbonHeight Ψ J h κ χ τ v)
          (h v.1 + (sheetSpacing Ψ J h (τ * κ s) v - h v.1)) s :=
      (hlin.add (sheetShift_hasDerivAt hΨ hκ hh hτ v s)).congr_of_eventuallyEq heq
    rw [hd.deriv]
    have hp := sheetSpacing_pos hΨ hh0 (cutoff_parameter_mem hκ hτ s) v
    linarith
  · have hsout : 1 < |s| := lt_of_not_ge hs
    have hχ : HasDerivAt χ (deriv χ (s * h v.1)) (s * h v.1) :=
      (hκ.contDiff_outer.differentiable (by simp) _).hasDerivAt
    have hcomp :
        HasDerivAt (fun t : ℝ => χ (t * h v.1))
          (deriv χ (s * h v.1) * h v.1) s :=
      hχ.comp s hlin
    have hb :
        |deriv χ (s * h v.1) * outerShift Ψ J h κ τ v| < 1 := by
      simpa only [abs_mul] using hsmall v (s * h v.1)
    rcases lt_or_ge s 0 with hsign | hsign
    · have hslt : s < -1 := by
        rw [abs_of_neg hsign] at hsout
        linarith
      have heq :
          ribbonHeight Ψ J h κ χ τ v =ᶠ[𝓝 s]
            (fun t : ℝ =>
              t * h v.1 - χ (t * h v.1) * outerShift Ψ J h κ τ v) := by
        filter_upwards [Iio_mem_nhds hslt] with t ht
        exact ribbonHeight_eq_below hΨ hκ hh0 τ v ht.le
      have hd :
          HasDerivAt (ribbonHeight Ψ J h κ χ τ v)
            (h v.1 -
              (deriv χ (s * h v.1) * h v.1) * outerShift Ψ J h κ τ v) s :=
        (hlin.sub (hcomp.mul_const (outerShift Ψ J h κ τ v))).congr_of_eventuallyEq heq
      rw [hd.deriv]
      have hp :
          0 < 1 - deriv χ (s * h v.1) * outerShift Ψ J h κ τ v := by
        linarith [(abs_lt.mp hb).2]
      calc
        0 < h v.1 *
            (1 - deriv χ (s * h v.1) * outerShift Ψ J h κ τ v) :=
          mul_pos (hh0 v.1) hp
        _ = h v.1 -
            (deriv χ (s * h v.1) * h v.1) * outerShift Ψ J h κ τ v := by
          ring
    · have hsgt : 1 < s := by
        simpa only [abs_of_nonneg hsign] using hsout
      have heq :
          ribbonHeight Ψ J h κ χ τ v =ᶠ[𝓝 s]
            (fun t : ℝ =>
              t * h v.1 + χ (t * h v.1) * outerShift Ψ J h κ τ v) := by
        filter_upwards [Ioi_mem_nhds hsgt] with t ht
        exact ribbonHeight_eq_above hΨ hκ hh0 τ v ht.le
      have hd :
          HasDerivAt (ribbonHeight Ψ J h κ χ τ v)
            (h v.1 +
              (deriv χ (s * h v.1) * h v.1) * outerShift Ψ J h κ τ v) s :=
        (hlin.add (hcomp.mul_const (outerShift Ψ J h κ τ v))).congr_of_eventuallyEq heq
      rw [hd.deriv]
      have hp :
          0 < 1 + deriv χ (s * h v.1) * outerShift Ψ J h κ τ v := by
        linarith [(abs_lt.mp hb).1]
      calc
        0 < h v.1 *
            (1 + deriv χ (s * h v.1) * outerShift Ψ J h κ τ v) :=
          mul_pos (hh0 v.1) hp
        _ = h v.1 +
            (deriv χ (s * h v.1) * h v.1) * outerShift Ψ J h κ τ v := by
          ring

/-- A linear map fixing the planar component has determinant equal to its vertical coefficient. -/
private theorem det_fixed_planar_component
    (L : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ))
    (hL : ∀ w, (L w).1 = w.1) :
    L.det = (L (0, 1)).2 := by
  classical
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1.1, p.1.2, p.2]
      invFun := fun x => ((x 0, x 1), x 2)
      left_inv := by
        rintro ⟨⟨x, y⟩, z⟩
        rfl
      right_inv := by
        intro x
        funext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro a p
        funext i
        fin_cases i <;> rfl }
  let b := (Pi.basisFun ℝ (Fin 3)).map e.symm
  have hcoord (p : (ℝ × ℝ) × ℝ) (i : Fin 3) :
      b.repr p i = e p i := by
    simp [b]
  have hb0 : b 0 = ((1, 0), 0) := by
    simp [b, e]
  have hb1 : b 1 = ((0, 1), 0) := by
    simp [b, e]
  have hb2 : b 2 = ((0, 0), 1) := by
    simp [b, e]
  let T := LinearMap.toMatrix b b L.toLinearMap
  have hentry (i j : Fin 3) :
      T i j = e (L (b j)) i := by
    calc
      T i j = b.repr (L.toLinearMap (b j)) i := by
        simp only [T, LinearMap.toMatrix_apply]
      _ = e (L.toLinearMap (b j)) i :=
        hcoord (L.toLinearMap (b j)) i
      _ = e (L (b j)) i := by rfl
  have hrow0 (j : Fin 3) :
      T 0 j = if j = 0 then 1 else 0 := by
    rw [hentry]
    change (L (b j)).1.1 = _
    rw [hL]
    fin_cases j <;> simp [hb0, hb1, hb2]
  have hrow1 (j : Fin 3) :
      T 1 j = if j = 1 then 1 else 0 := by
    rw [hentry]
    change (L (b j)).1.2 = _
    rw [hL]
    fin_cases j <;> simp [hb0, hb1, hb2]
  have h22 : T 2 2 = (L (0, 1)).2 := by
    rw [hentry, hb2]
    rfl
  change L.toLinearMap.det = (L (0, 1)).2
  rw [← LinearMap.det_toMatrix b]
  change T.det = (L (0, 1)).2
  simp [Matrix.det_fin_three, hrow0, hrow1, h22]

/-- If a map locally fixes the planar component, its determinant is its vertical derivative. -/
private theorem det_eq_vertical_deriv
    (F : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ))
    (p : (ℝ × ℝ) × ℝ)
    (hF : DifferentiableAt ℝ F p)
    (hfst : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 p, (F q).1 = q.1) :
    (fderiv ℝ F p).det = deriv (fun z : ℝ => (F (p.1, z)).2) p.2 := by
  let L := fderiv ℝ F p
  have hfstDeriv :
      HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => (F q).1)
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp L) p :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  have hfst_rev :
      (fun q : (ℝ × ℝ) × ℝ => q.1) =ᶠ[𝓝 p]
        (fun q : (ℝ × ℝ) × ℝ => (F q).1) := by
    filter_upwards [hfst] with q hq
    exact hq.symm
  have hproj :
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp L =
        ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
    (hfstDeriv.congr_of_eventuallyEq hfst_rev).unique
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt)
  have hL : ∀ w : (ℝ × ℝ) × ℝ, (L w).1 = w.1 := by
    intro w
    exact congrArg
      (fun T : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) => T w) hproj
  have hpath : HasDerivAt (fun z : ℝ => (p.1, z)) (0, (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hslice :
      HasDerivAt (fun z : ℝ => F (p.1, z)) (L (0, 1)) p.2 :=
    hF.hasFDerivAt.comp_hasDerivAt p.2 hpath
  have hsnd :
      HasDerivAt (fun z : ℝ => (F (p.1, z)).2) (L (0, 1)).2 p.2 :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt p.2 hslice
  exact (det_fixed_planar_component L hL).trans hsnd.deriv.symm

/-- Outside the ribbon, the small displacement condition preserves orientation. -/
private theorem ribbon_det_pos_outside
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ q, 0 < h q)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ u y, |deriv χ y| * |outerShift Ψ J h κ τ u| < 1)
    {u : ℝ × ℝ} {y : ℝ} (hy : h u.1 < |y|) :
    0 < (fderiv ℝ (ribbon Ψ J h κ χ τ) (u, y)).det := by
  have hF : DifferentiableAt ℝ (ribbon Ψ J h κ χ τ) (u, y) := by
    obtain ⟨r, hr⟩ := transition_preimage hτ
    have hp : ContDiff ℝ ∞
        (fun p : (ℝ × ℝ) × ℝ => (r, p)) :=
      contDiff_const.prodMk contDiff_id
    have hsmooth :
        ContDiff ℝ ∞ (ribbon Ψ J h κ χ (Real.smoothTransition r)) :=
      (contDiff_ribbon hΨ hκ hh hh0).comp hp
    rw [hr] at hsmooth
    exact hsmooth.differentiable (by simp) (u, y)
  have hhcont :
      Continuous (fun p : (ℝ × ℝ) × ℝ => h p.1.1) :=
    hh.continuous.comp continuous_fst.fst
  have hycont :
      Continuous (fun p : (ℝ × ℝ) × ℝ => |p.2|) :=
    continuous_snd.abs
  have hnear :
      ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 (u, y), h p.1.1 < |p.2| :=
    (isOpen_lt hhcont hycont).mem_nhds hy
  have hfst :
      ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 (u, y),
        (ribbon Ψ J h κ χ τ p).1 = p.1 := by
    filter_upwards [hnear] with p hp
    have hs : 1 ≤ |p.2 / h p.1.1| := by
      rw [abs_div, abs_of_pos (hh0 p.1.1)]
      exact (le_div_iff₀ (hh0 p.1.1)).2
        (by simpa only [one_mul] using hp.le)
    simp only [ribbon, hκ.core_zero _ hs, mul_zero, hΨ.zero]
  rw [det_eq_vertical_deriv (ribbon Ψ J h κ χ τ) (u, y) hF hfst]
  change 0 < deriv (fun z : ℝ => (ribbon Ψ J h κ χ τ (u, z)).2) y
  let D : ℝ := outerShift Ψ J h κ τ u
  have hχ : HasDerivAt χ (deriv χ y) y :=
    (hκ.contDiff_outer.differentiable (by simp) y).hasDerivAt
  have hb : |deriv χ y * D| < 1 := by
    simpa only [D, abs_mul] using hsmall u y
  rcases lt_or_ge y 0 with hsign | hsign
  · have hyneg : y < -h u.1 := by
      rw [abs_of_neg hsign] at hy
      linarith
    have heq :
        (fun z : ℝ => (ribbon Ψ J h κ χ τ (u, z)).2) =ᶠ[𝓝 y]
          (fun z : ℝ => z - χ z * D) := by
      filter_upwards [Iio_mem_nhds hyneg] with z hz
      have hz' : h u.1 ≤ -z := by
        change z < -h u.1 at hz
        linarith
      have hodd := congrArg Prod.snd
        (ribbon_neg (Ψ := Ψ) (J := J) (h := h) hκ τ u (-z))
      rw [ribbon_above hΨ hκ hh0 (τ := τ) (u := u) hz'] at hodd
      change (ribbon Ψ J h κ χ τ (u, -(-z))).2 =
        -(-z + χ (-z) * D) at hodd
      have hodd' :
          (ribbon Ψ J h κ χ τ (u, z)).2 = -(-z + χ z * D) := by
        simpa only [neg_neg, hκ.outer_even] using hodd
      calc
        (ribbon Ψ J h κ χ τ (u, z)).2 = -(-z + χ z * D) := hodd'
        _ = z - χ z * D := by ring
    have hd :
        HasDerivAt (fun z : ℝ => (ribbon Ψ J h κ χ τ (u, z)).2)
          (1 - deriv χ y * D) y :=
      ((hasDerivAt_id y).sub (hχ.mul_const D)).congr_of_eventuallyEq heq
    rw [hd.deriv]
    linarith [(abs_lt.mp hb).2]
  · have hypos : h u.1 < y := by
      simpa only [abs_of_nonneg hsign] using hy
    have heq :
        (fun z : ℝ => (ribbon Ψ J h κ χ τ (u, z)).2) =ᶠ[𝓝 y]
          (fun z : ℝ => z + χ z * D) := by
      filter_upwards [Ioi_mem_nhds hypos] with z hz
      exact congrArg Prod.snd
        (ribbon_above hΨ hκ hh0 (τ := τ) (u := u) hz.le)
    have hd :
        HasDerivAt (fun z : ℝ => (ribbon Ψ J h κ χ τ (u, z)).2)
          (1 + deriv χ y * D) y :=
      ((hasDerivAt_id y).add (hχ.mul_const D)).congr_of_eventuallyEq heq
    rw [hd.deriv]
    linarith [(abs_lt.mp hb).1]

/-- If the displacement outside is small, the map is one-to-one and onto with positive determinant. -/
theorem ribbon_bijective (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₀ y₁) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ q, 0 < h q) (hhy : ∀ q, h q < y₀) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ u y, |deriv χ y| * |outerShift Ψ J h κ τ u| < 1) :
    Function.Bijective (ribbon Ψ J h κ χ τ) ∧ ∀ p, 0 < (fderiv ℝ (ribbon Ψ J h κ χ τ) p).det := by
  constructor
  · apply ribbon_bijective_of_height_bijective hΨ hκ hh0 hτ
    intro v
    constructor
    · exact (ribbonHeight_strictMono hΨ hκ hh hh0 hhy hτ hsmall v).injective
    · exact ribbonHeight_surjective hκ hh0 v
        (ribbonHeight_contDiff hΨ hκ hh hτ v).continuous
  · rintro ⟨u, y⟩
    by_cases hy : |y| ≤ h u.1
    · exact ribbon_det_pos_core hΨ hκ hh hh0 hhy hτ hy
    · exact ribbon_det_pos_outside hΨ hκ hh hh0 hτ hsmall (lt_of_not_ge hy)

end PlasmaEnergy
