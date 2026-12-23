-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# Steps, tents and periodic extensions
-/

open scoped ContDiff Topology
open Set Filter

namespace PlasmaEnergy

/-- The primitive of a continuous real function has that function as its derivative. -/
private lemma step_integral_hasDerivAt {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, φ s) (φ t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hφ.intervalIntegrable 0 t)
    (hφ.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t))
    hφ.continuousAt

/-- Integrating a bump with inner radius `r` gives a nondecreasing primitive
whose total increase is at least `2 * r`. -/
private lemma exists_step_primitive {r : ℝ} (hr : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ t ≤ 0, g t = 0) ∧
      (∀ t, 1 ≤ t → g t = g 1) ∧
      (∀ t, g t ∈ Icc (0 : ℝ) (g 1)) ∧
      2 * r ≤ g 1 ∧
      ∀ t, deriv g t ∈ Icc (0 : ℝ) 1 := by
  let φ : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := r
      rOut := 1 / 2
      rIn_pos := hr
      rIn_lt_rOut := hrhalf }
  have hφ : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  let g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ s
  have hd (t : ℝ) : HasDerivAt g (φ t) t :=
    step_integral_hasDerivAt hφ.continuous t
  have hdg : deriv g = (φ : ℝ → ℝ) :=
    funext (fun t => (hd t).deriv)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [hdg]
    exact hφ
  have hφzero (s : ℝ) (hs : s ≤ 0) : φ s = 0 := by
    apply φ.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist s (1 / 2)
    rw [Real.dist_eq,
      abs_of_nonpos (show s - (1 / 2 : ℝ) ≤ 0 by linarith)]
    linarith
  have hφtail (s : ℝ) (hs : 1 ≤ s) : φ s = 0 := by
    apply φ.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist s (1 / 2)
    rw [Real.dist_eq,
      abs_of_nonneg (show 0 ≤ s - (1 / 2 : ℝ) by linarith)]
    linarith
  have hgzero (t : ℝ) (ht : t ≤ 0) : g t = 0 := by
    change (∫ s in (0 : ℝ)..t, φ s) = 0
    calc
      (∫ s in (0 : ℝ)..t, φ s) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc t 0 := by
          simpa only [uIcc_of_ge ht] using hs
        exact hφzero s hs'.2
      _ = 0 := by simp
  have hgone (t : ℝ) (ht : 1 ≤ t) : g t = g 1 := by
    have htail : (∫ s in (1 : ℝ)..t, φ s) = 0 := by
      calc
        (∫ s in (1 : ℝ)..t, φ s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hs' : s ∈ Icc (1 : ℝ) t := by
            simpa only [uIcc_of_le ht] using hs
          exact hφtail s hs'.1
        _ = 0 := by simp
    change (∫ s in (0 : ℝ)..t, φ s) = ∫ s in (0 : ℝ)..1, φ s
    calc
      (∫ s in (0 : ℝ)..t, φ s) =
          (∫ s in (0 : ℝ)..1, φ s) + ∫ s in (1 : ℝ)..t, φ s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ.continuous.intervalIntegrable 0 1)
          (hφ.continuous.intervalIntegrable 1 t)).symm
      _ = ∫ s in (0 : ℝ)..1, φ s := by rw [htail, add_zero]
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [hdg]
    exact φ.nonneg
  have hinner_le : (1 / 2 : ℝ) - r ≤ 1 / 2 + r := by
    linarith
  have hinner :
      (∫ s in ((1 / 2 : ℝ) - r)..((1 / 2 : ℝ) + r), φ s) = 2 * r := by
    calc
      (∫ s in ((1 / 2 : ℝ) - r)..((1 / 2 : ℝ) + r), φ s) =
          ∫ _ in ((1 / 2 : ℝ) - r)..((1 / 2 : ℝ) + r), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc ((1 / 2 : ℝ) - r) ((1 / 2 : ℝ) + r) := by
          simpa only [uIcc_of_le hinner_le] using hs
        apply φ.one_of_mem_closedBall
        change dist s (1 / 2 : ℝ) ≤ r
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith only [hs'.1, hs'.2]
      _ = 2 * r := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one]
        ring
  refine ⟨g, hg, hgzero, hgone, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rcases le_total t 0 with ht | ht
      · exact le_of_eq (hgzero t ht).symm
      · simpa only [hgzero 0 le_rfl] using hmono ht
    · rcases le_total t 1 with ht | ht
      · exact hmono ht
      · exact le_of_eq (hgone t ht)
  · rw [← hinner]
    change
      (∫ s in ((1 / 2 : ℝ) - r)..((1 / 2 : ℝ) + r), φ s) ≤
        ∫ s in (0 : ℝ)..1, φ s
    exact intervalIntegral.integral_mono_interval
      (by linarith only [hrhalf])
      hinner_le
      (by linarith only [hrhalf])
      (Filter.Eventually.of_forall (fun s : ℝ => φ.nonneg))
      (hφ.continuous.intervalIntegrable 0 1)
  · intro t
    rw [hdg]
    exact ⟨φ.nonneg, φ.le_one⟩

/-- A smooth step from `0` to `1` whose slope is at most `1 + σ`. -/
theorem exists_step {σ : ℝ} (hσ : 0 < σ) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ 0, θ t = 0) ∧ (∀ t, 1 ≤ t → θ t = 1) ∧
    (∀ t, θ t ∈ Icc (0 : ℝ) 1) ∧ ∀ t, deriv θ t ∈ Icc 0 (1 + σ) := by
  have hK : 0 < 1 + σ := by linarith
  have hden : 0 < 2 * (1 + σ) := mul_pos (by norm_num) hK
  let r : ℝ := 1 / (2 * (1 + σ))
  have hr : 0 < r := div_pos (by norm_num) hden
  have hrhalf : r < 1 / 2 := by
    dsimp only [r]
    apply (div_lt_iff₀ hden).2
    nlinarith only [hσ]
  have hrden : r * (2 * (1 + σ)) = 1 := by
    dsimp only [r]
    exact div_mul_cancel₀ 1 (ne_of_gt hden)
  have hrK : (1 + σ) * (2 * r) = 1 := by
    nlinarith only [hrden]
  obtain ⟨g, hg, hzero, hone, hval, hmass, hder⟩ :=
    exists_step_primitive hr hrhalf
  have hI : 0 < g 1 :=
    lt_of_lt_of_le (mul_pos (by norm_num) hr) hmass
  have hKI : 1 ≤ (1 + σ) * g 1 := by
    calc
      1 = (1 + σ) * (2 * r) := hrK.symm
      _ ≤ (1 + σ) * g 1 := mul_le_mul_of_nonneg_left hmass hK.le
  refine ⟨(fun t => g t / g 1), hg.div_const _, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change g t / g 1 = 0
    rw [hzero t ht, zero_div]
  · intro t ht
    change g t / g 1 = 1
    rw [hone t ht, div_self (ne_of_gt hI)]
  · intro t
    constructor
    · exact div_nonneg (hval t).1 hI.le
    · apply (div_le_iff₀ hI).2
      simpa only [one_mul] using (hval t).2
  · intro t
    have hd :
        deriv (fun s : ℝ => g s / g 1) t = deriv g t / g 1 :=
      (((hg.differentiable (by simp) t).hasDerivAt).div_const (g 1)).deriv
    rw [hd]
    constructor
    · exact div_nonneg (hder t).1 hI.le
    · exact (div_le_iff₀ hI).2 (le_trans (hder t).2 hKI)

/-- Each term in the derivative of a product of two steps has a controlled sign. -/
private lemma tent_deriv_bounds {θ : ℝ → ℝ} {K a b m : ℝ}
    (hθ : ContDiff ℝ ∞ θ)
    (hval : ∀ t, θ t ∈ Icc (0 : ℝ) 1)
    (hder : ∀ t, deriv θ t ∈ Icc (0 : ℝ) K)
    (hma : 0 < m - a) (hbm : 0 < b - m) (l : ℝ) :
    deriv (fun t : ℝ => θ ((t - a) / (m - a)) * θ ((b - t) / (b - m))) l ∈
      Icc (-(K / (b - m))) (K / (m - a)) := by
  have hdθ (t : ℝ) : HasDerivAt θ (deriv θ t) t :=
    (hθ.differentiable (by simp) t).hasDerivAt
  have hd₁ :
      HasDerivAt (fun t : ℝ => θ ((t - a) / (m - a)))
        (deriv θ ((l - a) / (m - a)) / (m - a)) l := by
    convert (hdθ ((l - a) / (m - a))).comp l
      (((hasDerivAt_id l).sub_const a).div_const (m - a)) using 1 <;>
      simp [div_eq_mul_inv, Function.comp_def]
  have hd₂ :
      HasDerivAt (fun t : ℝ => θ ((b - t) / (b - m)))
        (-(deriv θ ((b - l) / (b - m)) / (b - m))) l := by
    convert (hdθ ((b - l) / (b - m))).comp l
      (((hasDerivAt_const l b).sub (hasDerivAt_id l)).div_const (b - m))
      using 1 <;> simp [div_eq_mul_inv, Function.comp_def]
  have hd :
      deriv (fun t : ℝ => θ ((t - a) / (m - a)) * θ ((b - t) / (b - m))) l =
        deriv θ ((l - a) / (m - a)) / (m - a) * θ ((b - l) / (b - m)) -
          θ ((l - a) / (m - a)) *
            (deriv θ ((b - l) / (b - m)) / (b - m)) := by
    have hprod :
        ((fun t : ℝ => θ ((t - a) / (m - a))) *
          (fun t : ℝ => θ ((b - t) / (b - m)))) =
        (fun t : ℝ => θ ((t - a) / (m - a)) * θ ((b - t) / (b - m))) := by
      funext t
      simp only [Pi.mul_apply]
    have hprodDeriv := (hd₁.mul hd₂).deriv
    rw [hprod] at hprodDeriv
    simpa only [mul_neg, sub_eq_add_neg] using hprodDeriv
  rcases hval ((l - a) / (m - a)) with ⟨hu0, hu1⟩
  rcases hval ((b - l) / (b - m)) with ⟨hv0, hv1⟩
  have hA0 : 0 ≤ deriv θ ((l - a) / (m - a)) / (m - a) :=
    div_nonneg (hder _).1 hma.le
  have hAu : deriv θ ((l - a) / (m - a)) / (m - a) ≤ K / (m - a) :=
    div_le_div_of_nonneg_right (hder _).2 hma.le
  have hB0 : 0 ≤ deriv θ ((b - l) / (b - m)) / (b - m) :=
    div_nonneg (hder _).1 hbm.le
  have hBu : deriv θ ((b - l) / (b - m)) / (b - m) ≤ K / (b - m) :=
    div_le_div_of_nonneg_right (hder _).2 hbm.le
  rw [hd]
  constructor
  · nlinarith only [hBu, mul_nonneg hA0 hv0,
      mul_nonneg (sub_nonneg.mpr hu1) hB0]
  · nlinarith only [hAu, mul_nonneg hu0 hB0,
      mul_nonneg hA0 (sub_nonneg.mpr hv1)]

/-- A smooth tent over `(a, b)` with its top at `m`: it is `0` outside `(a, b)`. If `D` is small compared with the
distances from `m` to `a` and `b`, the function `l + c D tent(m, l)` increases strictly in `l` for `0 ≤ c ≤ 1`. -/
theorem exists_tent {a a' b' b : ℝ} (ha : a < a') (hb : b' < b) (hab : a' ≤ b') : ∃ β : ℝ → ℝ → ℝ,
    (∃ r > 0, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2) (Ioo (a' - r) (b' + r) ×ˢ univ)) ∧
    (∀ m ∈ Icc a' b', β m m = 1) ∧ (∀ m ∈ Icc a' b', ∀ l, l ≤ a ∨ b ≤ l → β m l = 0) ∧
    (∀ m l, β m l ∈ Icc (0 : ℝ) 1) ∧
    ∀ m ∈ Icc a' b', ∀ D, a' ≤ m + D → m + D ≤ b' → ∀ c ∈ Icc (0 : ℝ) 1, ∀ l, 0 < 1 + c * D * deriv (β m) l := by
  let L : ℝ := b' - a'
  let δ : ℝ := min (a' - a) (b - b')
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hδa : δ ≤ a' - a := min_le_left _ _
  have hδb : δ ≤ b - b' := min_le_right _ _
  have hden : 0 < L + 1 := by linarith
  let σ : ℝ := δ / (L + 1)
  have hσ : 0 < σ := div_pos hδ hden
  have hσeq : σ * (L + 1) = δ := by
    dsimp only [σ]
    exact div_mul_cancel₀ δ (ne_of_gt hden)
  have hsmall : σ * L < δ := by
    nlinarith only [hσeq, hσ]
  have hmarginA : (1 + σ) * L < b' - a := by
    dsimp only [L] at hsmall ⊢
    nlinarith only [hsmall, hδa]
  have hmarginB : (1 + σ) * L < b - a' := by
    dsimp only [L] at hsmall ⊢
    nlinarith only [hsmall, hδb]
  have hK : 0 < 1 + σ := by linarith
  obtain ⟨θ, hθ, hzero, hone, hval, hder⟩ := exists_step hσ
  let β : ℝ → ℝ → ℝ :=
    fun m l => θ ((l - a) / (m - a)) * θ ((b - l) / (b - m))
  let r : ℝ := δ / 2
  have hr : 0 < r := div_pos hδ (by norm_num)
  refine ⟨β, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨r, hr, ?_⟩
    intro q hq
    have hleft : a' - δ / 2 < q.1 := hq.1.1
    have hright : q.1 < b' + δ / 2 := hq.1.2
    have hqa : 0 < q.1 - a := by
      linarith only [hleft, hδa, hδ]
    have hqb : 0 < b - q.1 := by
      linarith only [hright, hδb, hδ]
    have hfirst :
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.2 - a) / (z.1 - a)) q :=
      (contDiffAt_snd.sub contDiffAt_const).div
        (contDiffAt_fst.sub contDiffAt_const) (ne_of_gt hqa)
    have hsecond :
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (b - z.2) / (b - z.1)) q :=
      (contDiffAt_const.sub contDiffAt_snd).div
        (contDiffAt_const.sub contDiffAt_fst) (ne_of_gt hqb)
    exact ((hθ.contDiffAt.comp q hfirst).mul
      (hθ.contDiffAt.comp q hsecond)).contDiffWithinAt
  · intro m hm
    have hma : 0 < m - a := by linarith [hm.1]
    have hbm : 0 < b - m := by linarith [hm.2]
    change θ ((m - a) / (m - a)) * θ ((b - m) / (b - m)) = 1
    simp only [div_self (ne_of_gt hma), div_self (ne_of_gt hbm),
      hone 1 le_rfl, mul_one]
  · intro m hm l hl
    have hma : 0 < m - a := by linarith [hm.1]
    have hbm : 0 < b - m := by linarith [hm.2]
    change θ ((l - a) / (m - a)) * θ ((b - l) / (b - m)) = 0
    rcases hl with hl | hl
    · have harg : (l - a) / (m - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hma.le
      rw [hzero _ harg, zero_mul]
    · have harg : (b - l) / (b - m) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hbm.le
      rw [hzero _ harg, mul_zero]
  · intro m l
    rcases hval ((l - a) / (m - a)) with ⟨hu0, hu1⟩
    rcases hval ((b - l) / (b - m)) with ⟨hv0, hv1⟩
    change θ ((l - a) / (m - a)) * θ ((b - l) / (b - m)) ∈
      Icc (0 : ℝ) 1
    constructor
    · exact mul_nonneg hu0 hv0
    · nlinarith only [hu1, mul_nonneg hu0 (sub_nonneg.mpr hv1)]
  · intro m hm D hDlow hDup c hc l
    have hma : 0 < m - a := by linarith [hm.1]
    have hbm : 0 < b - m := by linarith [hm.2]
    have hd := tent_deriv_bounds hθ hval hder hma hbm l
    have hdlo : -((1 + σ) / (b - m)) ≤ deriv (β m) l := hd.1
    have hdhi : deriv (β m) l ≤ (1 + σ) / (m - a) := hd.2
    rcases le_total 0 D with hD | hD
    · have hDupper : D ≤ b' - m := by linarith only [hDup]
      have hKD : (1 + σ) * D < b - m := by
        calc
          (1 + σ) * D ≤ (1 + σ) * (b' - m) :=
            mul_le_mul_of_nonneg_left hDupper hK.le
          _ < b - m := by
            have hnonneg := mul_nonneg hσ.le (sub_nonneg.mpr hm.1)
            dsimp only [L] at hmarginB
            nlinarith only [hmarginB, hnonneg]
      have hquot : D * ((1 + σ) / (b - m)) < 1 := by
        calc
          D * ((1 + σ) / (b - m)) = ((1 + σ) * D) / (b - m) := by ring
          _ < 1 := (div_lt_iff₀ hbm).2 (by simpa only [one_mul] using hKD)
      have hcD : c * D ≤ D := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.2 hD
      have hcap :
          c * D * ((1 + σ) / (b - m)) ≤ D * ((1 + σ) / (b - m)) :=
        mul_le_mul_of_nonneg_right hcD (div_nonneg hK.le hbm.le)
      have hmul :=
        mul_le_mul_of_nonneg_left hdlo (mul_nonneg hc.1 hD)
      nlinarith only [hquot, hcap, hmul]
    · have hDlower : -D ≤ m - a' := by linarith only [hDlow]
      have hKD : (1 + σ) * (-D) < m - a := by
        calc
          (1 + σ) * (-D) ≤ (1 + σ) * (m - a') :=
            mul_le_mul_of_nonneg_left hDlower hK.le
          _ < m - a := by
            have hnonneg := mul_nonneg hσ.le (sub_nonneg.mpr hm.2)
            dsimp only [L] at hmarginA
            nlinarith only [hmarginA, hnonneg]
      have hquot : (-D) * ((1 + σ) / (m - a)) < 1 := by
        calc
          (-D) * ((1 + σ) / (m - a)) = ((1 + σ) * (-D)) / (m - a) := by ring
          _ < 1 := (div_lt_iff₀ hma).2 (by simpa only [one_mul] using hKD)
      have hcD : c * (-D) ≤ -D := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hc.2 (neg_nonneg.mpr hD)
      have hcap :
          c * (-D) * ((1 + σ) / (m - a)) ≤ (-D) * ((1 + σ) / (m - a)) :=
        mul_le_mul_of_nonneg_right hcD (div_nonneg hK.le hma.le)
      have hmul :=
        mul_le_mul_of_nonpos_left hdhi
          (mul_nonpos_of_nonneg_of_nonpos hc.1 hD)
      nlinarith only [hquot, hcap, hmul]

/-- A smooth function that vanishes for `t ∉ [a, b]`, with `0 < a` and `b < p`, extends to a smooth function with the
period `p` in `t`. -/
theorem contDiff_fract {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) {a b p : ℝ} (ha : 0 < a) (hb : b < p) (hp : 0 < p)
    (h0 : ∀ t x, t ≤ a ∨ b ≤ t → f (t, x) = 0) :
    ContDiff ℝ ∞ fun q : ℝ × E => f (p * Int.fract (q.1 / p), q.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  let n : ℤ := ⌊q.1 / p⌋
  have hfloor_le : (n : ℝ) ≤ q.1 / p := Int.floor_le _
  have hfloor_lt : q.1 / p < (n : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hseam : q.1 / p = (n : ℝ)
  · -- Both cells adjacent to an integral quotient map into regions where `f` vanishes.
    have hleft : ∀ᶠ z : ℝ × E in 𝓝 q, (n : ℝ) - 1 < z.1 / p :=
      (isOpen_lt continuous_const (continuous_fst.div_const p)).mem_nhds (by
        change (n : ℝ) - 1 < q.1 / p
        rw [hseam]
        linarith)
    have hright : ∀ᶠ z : ℝ × E in 𝓝 q, z.1 / p < (n : ℝ) + 1 :=
      (isOpen_lt (continuous_fst.div_const p) continuous_const).mem_nhds
        hfloor_lt
    have hnear_zero :
        ∀ᶠ z : ℝ × E in 𝓝 q, p * (z.1 / p - (n : ℝ)) < a :=
      (isOpen_lt
        (continuous_const.mul ((continuous_fst.div_const p).sub continuous_const))
        continuous_const).mem_nhds (by
          change p * (q.1 / p - (n : ℝ)) < a
          simpa only [hseam, sub_self, mul_zero] using ha)
    have hnear_period :
        ∀ᶠ z : ℝ × E in 𝓝 q, b < p * (z.1 / p - (n : ℝ) + 1) :=
      (isOpen_lt continuous_const
        (continuous_const.mul
          (((continuous_fst.div_const p).sub continuous_const).add
            continuous_const))).mem_nhds (by
              change b < p * (q.1 / p - (n : ℝ) + 1)
              simpa only [hseam, sub_self, zero_add, mul_one] using hb)
    have hevent :
        (fun z : ℝ × E => f (p * Int.fract (z.1 / p), z.2)) =ᶠ[𝓝 q]
          (fun _ => (0 : F)) := by
      filter_upwards [hleft, hright, hnear_zero, hnear_period] with
        z hzleft hzright hzzero hzperiod
      by_cases hz : (n : ℝ) ≤ z.1 / p
      · have hfloor : ⌊z.1 / p⌋ = n :=
          Int.floor_eq_iff.mpr ⟨hz, hzright⟩
        apply h0 _ _
        left
        rw [Int.fract, hfloor]
        exact hzzero.le
      · have hzlt : z.1 / p < (n : ℝ) := lt_of_not_ge hz
        have hfloor : ⌊z.1 / p⌋ = n - 1 := by
          apply Int.floor_eq_iff.mpr
          constructor
          · push_cast
            linarith only [hzleft]
          · push_cast
            linarith only [hzlt]
        have harg :
            p * Int.fract (z.1 / p) =
              p * (z.1 / p - (n : ℝ) + 1) := by
          rw [Int.fract, hfloor]
          push_cast
          ring
        apply h0 _ _
        right
        rw [harg]
        exact hzperiod.le
    have hzero : ContDiffAt ℝ ∞ (fun _ : ℝ × E => (0 : F)) q :=
      contDiffAt_const
    first
    | exact hzero.congr_of_eventuallyEq hevent
    | exact hzero.congr_of_eventuallyEq hevent.symm
  · -- Inside a cell, reduction modulo `p` is a translation.
    have hstrict : (n : ℝ) < q.1 / p := by
      rcases lt_or_eq_of_le hfloor_le with h | h
      · exact h
      · exact (hseam h.symm).elim
    have hleft : ∀ᶠ z : ℝ × E in 𝓝 q, (n : ℝ) < z.1 / p :=
      (isOpen_lt continuous_const (continuous_fst.div_const p)).mem_nhds
        hstrict
    have hright : ∀ᶠ z : ℝ × E in 𝓝 q, z.1 / p < (n : ℝ) + 1 :=
      (isOpen_lt (continuous_fst.div_const p) continuous_const).mem_nhds
        hfloor_lt
    have hevent :
        (fun z : ℝ × E => f (p * Int.fract (z.1 / p), z.2)) =ᶠ[𝓝 q]
          (fun z => f (z.1 - p * (n : ℝ), z.2)) := by
      filter_upwards [hleft, hright] with z hzleft hzright
      have hfloor : ⌊z.1 / p⌋ = n :=
        Int.floor_eq_iff.mpr ⟨hzleft.le, hzright⟩
      have harg :
          p * Int.fract (z.1 / p) = z.1 - p * (n : ℝ) := by
        rw [Int.fract, hfloor]
        field_simp [ne_of_gt hp] <;> ring
      exact congrArg (fun t : ℝ => f (t, z.2)) harg
    have hsmooth :
        ContDiff ℝ ∞ (fun z : ℝ × E => f (z.1 - p * (n : ℝ), z.2)) :=
      hf.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    first
    | exact hsmooth.contDiffAt.congr_of_eventuallyEq hevent
    | exact hsmooth.contDiffAt.congr_of_eventuallyEq hevent.symm

end PlasmaEnergy
