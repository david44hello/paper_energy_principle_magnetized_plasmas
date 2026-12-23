-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# Integration of the bounds inside and outside the ribbon
-/

open MeasureTheory Set

namespace PlasmaEnergy

private theorem integral_const_Icc_eq (a b c : ℝ) (hab : a ≤ b) :
    (∫ x in Icc a b, c) = (b - a) * c := by
  rw [integral_const]
  change ((volume.restrict (Icc a b)) univ).toReal • c = (b - a) * c
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private theorem integral_Icc_indicator_Icc {a b c e A : ℝ}
    (hce : c ≤ e) (hca : a ≤ c) (heb : e ≤ b) :
    (∫ x in Icc a b, (Icc c e).indicator (fun _ : ℝ => A) x) =
      (e - c) * A := by
  have hsub : Icc c e ⊆ Icc a b := by
    intro x hx
    exact ⟨hca.trans hx.1, hx.2.trans heb⟩
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  simpa only [inter_eq_left.mpr hsub, inter_eq_right.mpr hsub] using
    (integral_const_Icc_eq c e A hce)

/-- The integral of a constant background plus a constant on a smaller interval. -/
private theorem ribbon_majorant_integral {H Y A B : ℝ}
    (hH : 0 ≤ H) (hHY : H ≤ Y) :
    IntegrableOn
      (fun y : ℝ => (Icc (-H) H).indicator (fun _ : ℝ => A) y + B)
      (Icc (-Y) Y) ∧
    (∫ y in Icc (-Y) Y,
      (Icc (-H) H).indicator (fun _ : ℝ => A) y + B) =
      2 * H * A + 2 * Y * B := by
  have hAint : IntegrableOn (fun _ : ℝ => A) (Icc (-Y) Y) :=
    continuousOn_const.integrableOn_Icc
  have hBint : IntegrableOn (fun _ : ℝ => B) (Icc (-Y) Y) :=
    continuousOn_const.integrableOn_Icc
  have hind :
      IntegrableOn ((Icc (-H) H).indicator (fun _ : ℝ => A))
        (Icc (-Y) Y) :=
    hAint.indicator measurableSet_Icc
  refine ⟨hind.add hBint, ?_⟩
  rw [integral_add hind hBint,
    integral_Icc_indicator_Icc
      (show -H ≤ H by linarith)
      (show -Y ≤ -H by linarith) hHY,
    integral_const_Icc_eq (-Y) Y B (by linarith)]
  ring

/-- A nonnegative constant upper bound also controls an integral whose value is
zero by the convention for nonintegrable functions. -/
private theorem integral_Icc_le_const_nonneg {a b B : ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, f x ≤ B) :
    (∫ x in Icc a b, f x) ≤ (b - a) * B := by
  by_cases hfi : IntegrableOn f (Icc a b)
  · have hconst : IntegrableOn (fun _ : ℝ => B) (Icc a b) :=
      continuousOn_const.integrableOn_Icc
    calc
      (∫ x in Icc a b, f x) ≤ ∫ x in Icc a b, B := by
        apply integral_mono_ae hfi hconst
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hf x hx
      _ = (b - a) * B := integral_const_Icc_eq a b B hab
  · rw [integral_undef hfi]
    exact mul_nonneg (sub_nonneg.mpr hab) hB

/-- Bounds inside and outside a symmetric interval give a nonnegative
step-function majorant. -/
private theorem integral_le_ribbon_majorant {Y H A B : ℝ}
    (hH : 0 ≤ H) (hHY : H ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℝ → ℝ}
    (hin : ∀ y ∈ Icc (-Y) Y, |y| ≤ H → f y ≤ A)
    (hout : ∀ y ∈ Icc (-Y) Y, H < |y| → f y ≤ B) :
    (∫ y in Icc (-Y) Y, f y) ≤ 2 * H * A + 2 * Y * B := by
  have hY : 0 ≤ Y := hH.trans hHY
  obtain ⟨hMint, hMval⟩ :=
    ribbon_majorant_integral (A := A) (B := B) hH hHY
  by_cases hf : IntegrableOn f (Icc (-Y) Y)
  · calc
      (∫ y in Icc (-Y) Y, f y) ≤
          ∫ y in Icc (-Y) Y,
            (Icc (-H) H).indicator (fun _ : ℝ => A) y + B := by
        apply integral_mono_ae hf hMint
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hyH : |y| ≤ H
        · have hyI : y ∈ Icc (-H) H := abs_le.mp hyH
          have hbound : f y ≤ A + B := by
            linarith [hin y hy hyH]
          simpa [Set.indicator, hyI] using hbound
        · have hyI : y ∉ Icc (-H) H := by
            intro hyI
            exact hyH (abs_le.mpr hyI)
          simpa [Set.indicator, hyI] using
            (hout y hy (lt_of_not_ge hyH))
      _ = 2 * H * A + 2 * Y * B := hMval
  · rw [integral_undef hf]
    positivity

/-- Upper bounds for a function in the ribbon `|y| ≤ h(q)` and outside give an upper bound for its integral. -/
theorem integral_le_of_ribbon_bounds {α β Y d C₀ C₂ : ℝ} (hαβ : α ≤ β) (hd : 0 < d) (hd1 : d ≤ 1) (hC₀ : 0 ≤ C₀)
    (hC₂ : 0 ≤ C₂) {h : ℝ → ℝ} (hh : Continuous h) (hh1 : ∀ q, d ^ 6 ≤ h q ∧ h q ≤ d ^ 4 + d ^ 6) (hY : ∀ q, h q ≤ Y)
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc α β ×ˢ Icc (-Y) Y))
    (h1 : ∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y, |y| ≤ h q → G q y ≤ C₀)
    (h2 : ∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y, h q < |y| → G q y ≤ C₂ * d ^ 6) :
    ∫ q in Icc α β, ∫ y in Icc (-Y) Y, G q y ≤ (β - α) * (4 * C₀ + 2 * Y * C₂) * d ^ 4 := by
  have hd4 : 0 ≤ d ^ 4 := pow_nonneg hd.le 4
  have hd6 : 0 ≤ d ^ 6 := pow_nonneg hd.le 6
  have hd2 : d * d ≤ 1 := by
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hd64 : d ^ 6 ≤ d ^ 4 := by
    calc
      d ^ 6 = d ^ 4 * (d * d) := by ring
      _ ≤ d ^ 4 * 1 := mul_le_mul_of_nonneg_left hd2 hd4
      _ = d ^ 4 := mul_one _
  have hY0 : 0 ≤ Y :=
    (hd6.trans (hh1 α).1).trans (hY α)
  have hB : 0 ≤ (4 * C₀ + 2 * Y * C₂) * d ^ 4 := by
    positivity
  have hpoint : ∀ q ∈ Icc α β,
      (∫ y in Icc (-Y) Y, G q y) ≤
        (4 * C₀ + 2 * Y * C₂) * d ^ 4 := by
    intro q hq
    have hH0 : 0 ≤ h q := hd6.trans (hh1 q).1
    have hwidth : h q ≤ 2 * d ^ 4 := by
      linarith [(hh1 q).2]
    have hwidthC := mul_le_mul_of_nonneg_right hwidth hC₀
    have htail :
        2 * Y * C₂ * d ^ 6 ≤ 2 * Y * C₂ * d ^ 4 :=
      mul_le_mul_of_nonneg_left hd64
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hY0) hC₂)
    calc
      (∫ y in Icc (-Y) Y, G q y) ≤
          2 * h q * C₀ + 2 * Y * (C₂ * d ^ 6) :=
        integral_le_ribbon_majorant hH0 (hY q) hC₀
          (mul_nonneg hC₂ hd6) (h1 q hq) (h2 q hq)
      _ ≤ (4 * C₀ + 2 * Y * C₂) * d ^ 4 := by
        nlinarith only [hwidthC, htail]
  calc
    (∫ q in Icc α β, ∫ y in Icc (-Y) Y, G q y) ≤
        (β - α) * ((4 * C₀ + 2 * Y * C₂) * d ^ 4) :=
      integral_Icc_le_const_nonneg hαβ hB hpoint
    _ = (β - α) * (4 * C₀ + 2 * Y * C₂) * d ^ 4 := by ring

/-- Subtracting a constant on the core yields a signed step-function majorant. -/
private theorem integral_le_ribbon_core_majorant {Y H A B m η : ℝ}
    (hH : 0 ≤ H) (hHY : H ≤ Y) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hηm : η * (A + m) ≤ m / 2)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-Y) Y))
    (hin : ∀ y ∈ Icc (-Y) Y, |y| ≤ H → f y ≤ A)
    (hout : ∀ y ∈ Icc (-Y) Y, H < |y| → f y ≤ B)
    (hcore : ∀ y ∈ Icc (-Y) Y, |y| ≤ (1 - η) * H → f y ≤ -m) :
    (∫ y in Icc (-Y) Y, f y) ≤ -m * H + 2 * Y * B := by
  let r : ℝ := (1 - η) * H
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    exact mul_nonneg (sub_nonneg.mpr hη1) hH
  have hrH : r ≤ H := by
    dsimp only [r]
    nlinarith only [mul_nonneg hη hH]
  have hrY : r ≤ Y := hrH.trans hHY
  obtain ⟨hMint, hMval⟩ :=
    ribbon_majorant_integral (A := A) (B := B) hH hHY
  have hcconst :
      IntegrableOn (fun _ : ℝ => -(m + A)) (Icc (-Y) Y) :=
    continuousOn_const.integrableOn_Icc
  have hcint :
      IntegrableOn
        ((Icc (-r) r).indicator (fun _ : ℝ => -(m + A)))
        (Icc (-Y) Y) :=
    hcconst.indicator measurableSet_Icc
  have hcval :
      (∫ y in Icc (-Y) Y,
        (Icc (-r) r).indicator (fun _ : ℝ => -(m + A)) y) =
        2 * r * (-(m + A)) := by
    rw [integral_Icc_indicator_Icc
      (show -r ≤ r by linarith)
      (show -Y ≤ -r by linarith) hrY]
    ring
  have hpoint : ∀ y ∈ Icc (-Y) Y,
      f y ≤
        ((Icc (-H) H).indicator (fun _ : ℝ => A) y + B) +
          (Icc (-r) r).indicator (fun _ : ℝ => -(m + A)) y := by
    intro y hy
    by_cases hyR : |y| ≤ r
    · have hyIR : y ∈ Icc (-r) r := abs_le.mp hyR
      have hyIH : y ∈ Icc (-H) H := abs_le.mp (hyR.trans hrH)
      have hbound : f y ≤ A + B + (-(m + A)) := by
        linarith [hcore y hy hyR]
      simpa [Set.indicator, hyIH, hyIR] using hbound
    · have hyIR : y ∉ Icc (-r) r := by
        intro hyIR
        exact hyR (abs_le.mpr hyIR)
      by_cases hyH : |y| ≤ H
      · have hyIH : y ∈ Icc (-H) H := abs_le.mp hyH
        have hbound : f y ≤ A + B := by
          linarith [hin y hy hyH]
        simpa [Set.indicator, hyIH, hyIR] using hbound
      · have hyIH : y ∉ Icc (-H) H := by
          intro hyIH
          exact hyH (abs_le.mpr hyIH)
        simpa [Set.indicator, hyIH, hyIR] using
          (hout y hy (lt_of_not_ge hyH))
  calc
    (∫ y in Icc (-Y) Y, f y) ≤
        ∫ y in Icc (-Y) Y,
          ((Icc (-H) H).indicator (fun _ : ℝ => A) y + B) +
            (Icc (-r) r).indicator (fun _ : ℝ => -(m + A)) y := by
      apply integral_mono_ae hf (hMint.add hcint)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hpoint y hy
    _ = 2 * H * A + 2 * Y * B + 2 * r * (-(m + A)) := by
      rw [integral_add hMint hcint, hMval, hcval]
    _ ≤ -m * H + 2 * Y * B := by
      have hscale := mul_le_mul_of_nonneg_right hηm hH
      dsimp only [r]
      nlinarith only [hscale]

/-- A central interval of radius `d / 2` contains a subinterval of length
`d / 2` inside the ambient interval. -/
private theorem ribbon_core_subinterval {α β q₀ d : ℝ}
    (hq₀ : q₀ ∈ Icc α β) (hd : 0 ≤ d) (hdL : d ≤ β - α) :
    ∃ a b : ℝ, a ≤ b ∧ α ≤ a ∧ b ≤ β ∧ b - a = d / 2 ∧
      ∀ q ∈ Icc a b, |q - q₀| ≤ d / 2 := by
  by_cases hr : q₀ + d / 2 ≤ β
  · refine ⟨q₀, q₀ + d / 2, by linarith, hq₀.1, hr, by ring, ?_⟩
    intro q hq
    apply abs_le.mpr
    constructor <;> linarith [hq.1, hq.2]
  · have hl : α ≤ q₀ - d / 2 := by
      linarith
    refine ⟨q₀ - d / 2, q₀, by linarith, hl, hq₀.2, by ring, ?_⟩
    intro q hq
    apply abs_le.mpr
    constructor <;> linarith [hq.1, hq.2]

/-- Integrating one variable of a continuous function on a compact rectangle
gives an integrable function of the other variable. -/
private theorem integrableOn_ribbon_inner_integral {α β Y : ℝ}
    {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      (Icc α β ×ˢ Icc (-Y) Y)) :
    IntegrableOn (fun q : ℝ => ∫ y in Icc (-Y) Y, G q y) (Icc α β) := by
  have hprod :
      Integrable (fun p : ℝ × ℝ => G p.1 p.2)
        ((volume.restrict (Icc α β)).prod
          (volume.restrict (Icc (-Y) Y))) := by
    rw [Measure.prod_restrict]
    exact hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hprod.integral_prod_left

/-- The core gives a negative contribution of order `d⁵`, while the remaining
contribution has order `d⁶`. -/
private theorem integral_le_of_ribbon_core_bounds
    {α β Y q₀ C₀ C₂ m η d : ℝ}
    (hαβ : α < β) (hq₀ : q₀ ∈ Icc α β)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdL : d ≤ β - α)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hm : 0 < m)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η * (C₀ + m) ≤ m / 2)
    {h : ℝ → ℝ} (hh : Continuous h)
    (hh1 : ∀ q, d ^ 6 ≤ h q ∧ h q ≤ d ^ 4 + d ^ 6)
    (hY : ∀ q, h q ≤ Y)
    (hplateau : ∀ q, |q - q₀| ≤ d / 2 → h q = d ^ 4 + d ^ 6)
    (hfar : ∀ q ∈ Icc α β, d ≤ |q - q₀| → h q = d ^ 6)
    {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      (Icc α β ×ˢ Icc (-Y) Y))
    (h1 : ∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y,
      |y| ≤ h q → G q y ≤ C₀)
    (h2 : ∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y,
      h q < |y| → G q y ≤ C₂ * d ^ 6)
    (h3 : ∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y,
      |q - q₀| < d → |y| ≤ (1 - η) * h q → G q y ≤ -m) :
    (∫ q in Icc α β, ∫ y in Icc (-Y) Y, G q y) ≤
      -(m * d ^ 5) / 2 +
        (β - α) * (2 * C₀ + 2 * Y * C₂) * d ^ 6 := by
  have hd6 : 0 ≤ d ^ 6 := pow_nonneg hd.le 6
  have hCd6 : 0 ≤ C₀ * d ^ 6 := mul_nonneg hC₀ hd6
  have hmd6 : 0 ≤ m * d ^ 6 := mul_nonneg hm.le hd6
  let B : ℝ := (2 * C₀ + 2 * Y * C₂) * d ^ 6
  have hnear : ∀ q ∈ Icc α β, |q - q₀| < d →
      (∫ y in Icc (-Y) Y, G q y) ≤
        -m * h q + 2 * Y * (C₂ * d ^ 6) := by
    intro q hq hqd
    have hslice : ContinuousOn (fun y : ℝ => G q y) (Icc (-Y) Y) := by
      exact hG.comp
        (show ContinuousOn (fun y : ℝ => (q, y)) (Icc (-Y) Y) from
          (continuous_const.prodMk continuous_id).continuousOn)
        (by
          intro y hy
          exact ⟨hq, hy⟩)
    exact integral_le_ribbon_core_majorant
      (hd6.trans (hh1 q).1) (hY q) (mul_nonneg hC₂ hd6)
      hη.le hη1.le hηm hslice.integrableOn_Icc
      (h1 q hq) (h2 q hq)
      (fun y hy hyr => h3 q hq y hy hqd hyr)
  have hpoint : ∀ q ∈ Icc α β,
      (∫ y in Icc (-Y) Y, G q y) ≤ B := by
    intro q hq
    by_cases hqd : |q - q₀| < d
    · have hn := hnear q hq hqd
      have hHm : 0 ≤ m * h q :=
        mul_nonneg hm.le (hd6.trans (hh1 q).1)
      dsimp only [B]
      nlinarith only [hn, hHm, hCd6]
    · have hbound := integral_le_ribbon_majorant
        (hd6.trans (hh1 q).1) (hY q) hC₀
        (mul_nonneg hC₂ hd6) (h1 q hq) (h2 q hq)
      rw [hfar q hq (le_of_not_gt hqd)] at hbound
      dsimp only [B]
      nlinarith only [hbound]
  have hplateaupoint : ∀ q ∈ Icc α β, |q - q₀| ≤ d / 2 →
      (∫ y in Icc (-Y) Y, G q y) ≤ -(m * d ^ 4) + B := by
    intro q hq hqd
    have hqd' : |q - q₀| < d := by
      linarith
    have hn := hnear q hq hqd'
    rw [hplateau q hqd] at hn
    dsimp only [B]
    nlinarith only [hn, hmd6, hCd6]
  obtain ⟨a, b, hab, hαa, hbβ, hba, hcore⟩ :=
    ribbon_core_subinterval hq₀ hd.le hdL
  have hAint :
      IntegrableOn (fun _ : ℝ => -(m * d ^ 4)) (Icc α β) :=
    continuousOn_const.integrableOn_Icc
  have hind :
      IntegrableOn
        ((Icc a b).indicator (fun _ : ℝ => -(m * d ^ 4)))
        (Icc α β) :=
    hAint.indicator measurableSet_Icc
  have hBint : IntegrableOn (fun _ : ℝ => B) (Icc α β) :=
    continuousOn_const.integrableOn_Icc
  have hmajorant : ∀ q ∈ Icc α β,
      (∫ y in Icc (-Y) Y, G q y) ≤
        (Icc a b).indicator (fun _ : ℝ => -(m * d ^ 4)) q + B := by
    intro q hq
    by_cases hqab : q ∈ Icc a b
    · simpa [Set.indicator, hqab] using
        (hplateaupoint q hq (hcore q hqab))
    · simpa [Set.indicator, hqab] using (hpoint q hq)
  calc
    (∫ q in Icc α β, ∫ y in Icc (-Y) Y, G q y) ≤
        ∫ q in Icc α β,
          (Icc a b).indicator (fun _ : ℝ => -(m * d ^ 4)) q + B := by
      apply integral_mono_ae
        (integrableOn_ribbon_inner_integral hG) (hind.add hBint)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      exact hmajorant q hq
    _ = (b - a) * (-(m * d ^ 4)) + (β - α) * B := by
      rw [integral_add hind hBint,
        integral_Icc_indicator_Icc hab hαa hbβ,
        integral_const_Icc_eq α β B hαβ.le]
    _ = -(m * d ^ 5) / 2 +
        (β - α) * (2 * C₀ + 2 * Y * C₂) * d ^ 6 := by
      rw [hba]
      dsimp only [B]
      ring

/-- If the function is also at most `-m < 0` in the core of the ribbon near `q₀`, where the ribbon has the thickness
`d⁴ + d⁶`, the integral is negative for small `d`. -/
theorem integral_neg_of_ribbon_bounds {α β Y q₀ C₀ C₂ m η : ℝ} (hαβ : α < β) (hq₀ : q₀ ∈ Icc α β) (hC₀ : 0 ≤ C₀)
    (hC₂ : 0 ≤ C₂) (hm : 0 < m) (hη : 0 < η) (hη1 : η < 1) (hηm : η * (C₀ + m) ≤ m / 2) :
    ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∀ h : ℝ → ℝ, Continuous h → (∀ q, d ^ 6 ≤ h q ∧ h q ≤ d ^ 4 + d ^ 6) →
      (∀ q, h q ≤ Y) → (∀ q, |q - q₀| ≤ d / 2 → h q = d ^ 4 + d ^ 6) →
      (∀ q ∈ Icc α β, d ≤ |q - q₀| → h q = d ^ 6) → ∀ G : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc α β ×ˢ Icc (-Y) Y) →
      (∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y, |y| ≤ h q → G q y ≤ C₀) →
      (∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y, h q < |y| → G q y ≤ C₂ * d ^ 6) →
      (∀ q ∈ Icc α β, ∀ y ∈ Icc (-Y) Y, |q - q₀| < d → |y| ≤ (1 - η) * h q → G q y ≤ -m) →
      ∫ q in Icc α β, ∫ y in Icc (-Y) Y, G q y < 0 := by
  have hL : 0 < β - α := sub_pos.mpr hαβ
  let K : ℝ := (β - α) * (2 * C₀ + 2 * |Y| * C₂)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hden : 0 < 2 * (K + 1) := by
    positivity
  let d₀ : ℝ := min 1 (min (β - α) (m / (2 * (K + 1))))
  have hd₀pos : 0 < d₀ := by
    dsimp only [d₀]
    exact lt_min_iff.mpr
      ⟨zero_lt_one, lt_min_iff.mpr ⟨hL, div_pos hm hden⟩⟩
  have hd₀1 : d₀ ≤ 1 := min_le_left _ _
  have hd₀L : d₀ ≤ β - α := by
    dsimp only [d₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hd₀cut : d₀ ≤ m / (2 * (K + 1)) := by
    dsimp only [d₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d₀, hd₀pos, ?_⟩
  intro d hd hdd h hh hh1 hY hplateau hfar G hG h1 h2 h3
  have hd1 : d ≤ 1 := hdd.le.trans hd₀1
  have hdL : d ≤ β - α := hdd.le.trans hd₀L
  have hsmall : d * (2 * (K + 1)) < m :=
    (lt_div_iff₀ hden).mp (lt_of_lt_of_le hdd hd₀cut)
  have hKd : K * d < m / 2 := by
    nlinarith only [hsmall, hd]
  have hKactual :
      (β - α) * (2 * C₀ + 2 * Y * C₂) ≤ K := by
    dsimp only [K]
    have hYC : Y * C₂ ≤ |Y| * C₂ :=
      mul_le_mul_of_nonneg_right (le_abs_self Y) hC₂
    have hsum : 2 * C₀ + 2 * Y * C₂ ≤
        2 * C₀ + 2 * |Y| * C₂ := by
      nlinarith only [hYC]
    exact mul_le_mul_of_nonneg_left hsum hL.le
  have hcoeff :
      (β - α) * (2 * C₀ + 2 * Y * C₂) * d - m / 2 < 0 := by
    have hcmp :=
      mul_le_mul_of_nonneg_right hKactual hd.le
    linarith
  have hnegative :
      -(m * d ^ 5) / 2 +
          (β - α) * (2 * C₀ + 2 * Y * C₂) * d ^ 6 < 0 := by
    calc
      -(m * d ^ 5) / 2 +
          (β - α) * (2 * C₀ + 2 * Y * C₂) * d ^ 6 =
          ((β - α) * (2 * C₀ + 2 * Y * C₂) * d - m / 2) *
            d ^ 5 := by ring
      _ < 0 := mul_neg_of_neg_of_pos hcoeff (pow_pos hd 5)
  exact lt_of_le_of_lt
    (integral_le_of_ribbon_core_bounds hαβ hq₀ hd hd1 hdL
      hC₀ hC₂ hm hη hη1 hηm hh hh1 hY hplateau hfar hG h1 h2 h3)
    hnegative

end PlasmaEnergy
