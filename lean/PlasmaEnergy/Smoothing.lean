-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# Smooth approximations of periodic functions
-/

open scoped ContDiff Topology NNReal Convolution
open MeasureTheory Set Filter

noncomputable section

namespace PlasmaEnergy

/-- Averaging against a kernel. -/
private def smoothAverage (ρ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, ρ t * f (x - t)

/-- Averaging preserves every period of the function. -/
private lemma smoothAverage_periodic {ρ f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ x, f (x + L) = f x) (x : ℝ) :
    smoothAverage ρ f (x + L) = smoothAverage ρ f x := by
  unfold smoothAverage
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show x + L - t = (x - t) + L by ring, hp (x - t)]

/-- A nonnegative kernel of integral one preserves interval bounds. -/
private lemma smoothAverage_mem_Icc {ρ f : ℝ → ℝ} {m M : ℝ}
    (hρint : Integrable ρ volume)
    (hρnonneg : ∀ t, 0 ≤ ρ t)
    (hρmass : (∫ t : ℝ, ρ t) = 1)
    (hb : ∀ x, f x ∈ Icc m M) (x : ℝ)
    (hi : Integrable (fun t : ℝ => ρ t * f (x - t)) volume) :
    smoothAverage ρ f x ∈ Icc m M := by
  constructor
  · change m ≤ ∫ t : ℝ, ρ t * f (x - t)
    calc
      m = ∫ t : ℝ, ρ t * m := by
        rw [integral_mul_const, hρmass, one_mul]
      _ ≤ ∫ t : ℝ, ρ t * f (x - t) :=
        integral_mono (hρint.mul_const m) hi
          (fun t => mul_le_mul_of_nonneg_left (hb (x - t)).1 (hρnonneg t))
  · change (∫ t : ℝ, ρ t * f (x - t)) ≤ M
    calc
      (∫ t : ℝ, ρ t * f (x - t)) ≤ ∫ t : ℝ, ρ t * M :=
        integral_mono hi (hρint.mul_const M)
          (fun t => mul_le_mul_of_nonneg_left (hb (x - t)).2 (hρnonneg t))
      _ = M := by
        rw [integral_mul_const, hρmass, one_mul]

/-- An average agrees with a constant if the kernel only samples that constant. -/
private lemma smoothAverage_eq_const {ρ f : ℝ → ℝ} {R x r : ℝ}
    (hρmass : (∫ t : ℝ, ρ t) = 1)
    (hsupport : ∀ t, R ≤ |t| → ρ t = 0)
    (hconst : ∀ y, |y - x| ≤ R → f y = r) :
    smoothAverage ρ f x = r := by
  have hpoint :
      (fun t : ℝ => ρ t * f (x - t)) = (fun t : ℝ => ρ t * r) := by
    funext t
    by_cases ht : |t| ≤ R
    · have heq : (x - t) - x = -t := by ring
      have hxt : |(x - t) - x| ≤ R := by
        simpa only [heq, abs_neg] using ht
      rw [hconst (x - t) hxt]
    · have hz : ρ t = 0 :=
        hsupport t (le_of_lt (lt_of_not_ge ht))
      simp only [hz, zero_mul]
  unfold smoothAverage
  rw [hpoint, integral_mul_const, hρmass, one_mul]

/-- Interval bounds give a uniform bound on the norm. -/
private lemma norm_le_of_interval_bounds {m M : ℝ} {f : ℝ → ℝ}
    (hb : ∀ x, f x ∈ Icc m M) (x : ℝ) :
    ‖f x‖ ≤ |m| + |M| := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hm : -|m| ≤ m := neg_abs_le m
    have hM : 0 ≤ |M| := abs_nonneg M
    linarith [(hb x).1]
  · have hm : 0 ≤ |m| := abs_nonneg m
    have hM : M ≤ |M| := le_abs_self M
    linarith [(hb x).2]

/-- A bounded measurable real function is locally integrable. -/
private lemma bounded_locallyIntegrable {m M : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc m M) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  have hc : IntegrableOn (fun _ : ℝ => |m| + |M|) s volume := by
    first
    | exact
        (continuous_const : Continuous (fun _ : ℝ => |m| + |M|)).integrableOn_compact hs
    | exact
        (continuous_const : Continuous (fun _ : ℝ => |m| + |M|)).continuousOn.integrableOn_compact hs
    | exact ContinuousOn.integrableOn_compact hs
        (continuous_const : Continuous (fun _ : ℝ => |m| + |M|)).continuousOn
  exact hc.mono' hf.aestronglyMeasurable.restrict
    (Eventually.of_forall fun x => norm_le_of_interval_bounds hb x)

/-- A nonnegative integrable kernel can be averaged against a bounded measurable function. -/
private lemma smoothAverage_integrable {ρ f : ℝ → ℝ} {m M : ℝ}
    (hρint : Integrable ρ volume)
    (hρnonneg : ∀ t, 0 ≤ ρ t)
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc m M) (x : ℝ) :
    Integrable (fun t : ℝ => ρ t * f (x - t)) volume := by
  have htrans : Measurable (fun t : ℝ => f (x - t)) :=
    hf.comp (measurable_const.sub measurable_id)
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ => ρ t * f (x - t)) volume :=
    hρint.aestronglyMeasurable.mul htrans.aestronglyMeasurable
  refine (hρint.mul_const (|m| + |M|)).mono' hmeas ?_
  filter_upwards [] with t
  calc
    ‖ρ t * f (x - t)‖ = ρ t * ‖f (x - t)‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρnonneg t)]
    _ ≤ ρ t * (|m| + |M|) :=
      mul_le_mul_of_nonneg_left
        (norm_le_of_interval_bounds hb (x - t)) (hρnonneg t)

/-- A pointwise weighted bound bounds an integral against a kernel of mass one. -/
private lemma abs_integral_mul_le {ρ u : ℝ → ℝ} {C : ℝ}
    (hρint : Integrable ρ volume)
    (hρmass : (∫ t : ℝ, ρ t) = 1)
    (hint : Integrable (fun t : ℝ => ρ t * u t) volume)
    (hbound : ∀ t, |ρ t * u t| ≤ ρ t * C) :
    |∫ t : ℝ, ρ t * u t| ≤ C := by
  have habsint : Integrable (fun t : ℝ => |ρ t * u t|) volume := by
    simpa only [Real.norm_eq_abs] using hint.norm
  calc
    |∫ t : ℝ, ρ t * u t| ≤ ∫ t : ℝ, |ρ t * u t| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume) (fun t : ℝ => ρ t * u t))
    _ ≤ ∫ t : ℝ, ρ t * C :=
      integral_mono habsint (hρint.mul_const C) hbound
    _ = C := by
      rw [integral_mul_const, hρmass, one_mul]

/-- Averaging against a nonnegative kernel of mass one preserves Lipschitz constants. -/
private lemma smoothAverage_lipschitz {ρ f : ℝ → ℝ} {K : ℝ≥0}
    (hρint : Integrable ρ volume)
    (hρnonneg : ∀ t, 0 ≤ ρ t)
    (hρmass : (∫ t : ℝ, ρ t) = 1)
    (hf : LipschitzWith K f)
    (hint : ∀ x, Integrable (fun t : ℝ => ρ t * f (x - t)) volume) :
    LipschitzWith K (smoothAverage ρ f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi :
      Integrable (fun t : ℝ => ρ t * (f (x - t) - f (y - t))) volume := by
    refine ((hint x).sub (hint y)).congr ?_
    filter_upwards [] with t
    simp only [Pi.sub_apply, mul_sub]
  have hdiff :
      smoothAverage ρ f x - smoothAverage ρ f y =
        ∫ t : ℝ, ρ t * (f (x - t) - f (y - t)) := by
    unfold smoothAverage
    simp_rw [mul_sub]
    rw [integral_sub (hint x) (hint y)]
  have hbound (t : ℝ) :
      |ρ t * (f (x - t) - f (y - t))| ≤
        ρ t * ((K : ℝ) * |x - y|) := by
    rw [abs_mul, abs_of_nonneg (hρnonneg t)]
    apply mul_le_mul_of_nonneg_left _ (hρnonneg t)
    have heq : (x - t) - (y - t) = x - y := by ring
    simpa only [Real.dist_eq, heq] using hf.dist_le_mul (x - t) (y - t)
  simp only [Real.dist_eq]
  rw [hdiff]
  exact abs_integral_mul_le hρint hρmass hi hbound

/-- An average supported within radius `R` approximates a Lipschitz function to within `K * R`. -/
private lemma smoothAverage_sub_self_le {ρ f : ℝ → ℝ} {K : ℝ≥0} {R : ℝ}
    (hρint : Integrable ρ volume)
    (hρnonneg : ∀ t, 0 ≤ ρ t)
    (hρmass : (∫ t : ℝ, ρ t) = 1)
    (hsupport : ∀ t, R ≤ |t| → ρ t = 0)
    (hf : LipschitzWith K f)
    (hint : ∀ x, Integrable (fun t : ℝ => ρ t * f (x - t)) volume)
    (x : ℝ) :
    |smoothAverage ρ f x - f x| ≤ (K : ℝ) * R := by
  have hi :
      Integrable (fun t : ℝ => ρ t * (f (x - t) - f x)) volume := by
    refine ((hint x).sub (hρint.mul_const (f x))).congr ?_
    filter_upwards [] with t
    simp only [Pi.sub_apply, mul_sub]
  have hdiff :
      smoothAverage ρ f x - f x =
        ∫ t : ℝ, ρ t * (f (x - t) - f x) := by
    unfold smoothAverage
    simp_rw [mul_sub]
    rw [integral_sub (hint x) (hρint.mul_const (f x)),
      integral_mul_const, hρmass, one_mul]
  have hbound (t : ℝ) :
      |ρ t * (f (x - t) - f x)| ≤ ρ t * ((K : ℝ) * R) := by
    by_cases ht : R ≤ |t|
    · simp [hsupport t ht]
    · rw [abs_mul, abs_of_nonneg (hρnonneg t)]
      apply mul_le_mul_of_nonneg_left _ (hρnonneg t)
      calc
        |f (x - t) - f x| ≤ (K : ℝ) * |t| := by
          have heq : (x - t) - x = -t := by ring
          simpa only [Real.dist_eq, heq, abs_neg] using hf.dist_le_mul (x - t) x
        _ ≤ (K : ℝ) * R :=
          mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht)) K.2
  rw [hdiff]
  exact abs_integral_mul_le hρint hρmass hi hbound

/-- The derivative of a Lipschitz real function is bounded by its Lipschitz constant. -/
private lemma lipschitz_abs_deriv_le {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) (x : ℝ) :
    |deriv f x| ≤ (K : ℝ) := by
  rw [← Real.norm_eq_abs]
  first
  | exact norm_deriv_le_of_lipschitz hf
  | exact norm_deriv_le_of_lipschitz hf x
  | exact hf.norm_deriv_le
  | exact hf.norm_deriv_le x

/-- Bumps whose outer radii are reciprocal integers and whose inner radii are half as large. -/
private def averagingBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := ((1 : ℝ) / (n + 1)) / 2
  rOut := (1 : ℝ) / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply half_lt_self
    positivity

/-- The outer radii of the averaging bumps tend to zero. -/
private lemma averagingBump_rOut_tendsto_zero :
    Tendsto (fun n : ℕ => (averagingBump n).rOut) atTop (𝓝 (0 : ℝ)) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    linarith
  change Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 (0 : ℝ))
  simpa only [one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp hden)

/-- The normalized averaging bump vanishes outside its outer radius. -/
private lemma averagingBump_normed_eq_zero (n : ℕ) (t : ℝ)
    (ht : (1 : ℝ) / (n + 1) ≤ |t|) :
    (averagingBump n).normed volume t = 0 := by
  by_contra hne
  have hm : t ∈ Function.support ((averagingBump n).normed volume) := hne
  rw [(averagingBump n).support_normed_eq] at hm
  have hlt : |t| < (1 : ℝ) / (n + 1) := by
    simpa [Metric.mem_ball, Real.dist_eq, averagingBump] using hm
  exact (not_lt_of_ge ht) hlt

/-- A compactly supported averaging bump can be integrated against a continuous function. -/
private lemma averagingBump_integrable_continuous {f : ℝ → ℝ}
    (hf : Continuous f) (n : ℕ) (x : ℝ) :
    Integrable
      (fun t : ℝ => (averagingBump n).normed volume t * f (x - t)) volume := by
  have hkernel : ContDiff ℝ ∞ ((averagingBump n).normed volume) :=
    (averagingBump n).contDiff_normed
  exact (averagingBump n).hasCompactSupport_normed.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hkernel.continuous hf.locallyIntegrable x

/-- These normalized bump averages converge almost everywhere for locally integrable functions. -/
private lemma averagingBump_ae_tendsto {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto
      (fun n => smoothAverage ((averagingBump n).normed volume) f x)
      atTop (𝓝 (f x)) := by
  have hratio :
      ∀ᶠ n : ℕ in atTop,
        (averagingBump n).rOut ≤ (2 : ℝ) * (averagingBump n).rIn :=
    Eventually.of_forall fun n => by
      dsimp [averagingBump]
      linarith
  change ∀ᵐ x,
    Tendsto
      (fun n => ((averagingBump n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)
      atTop (𝓝 (f x))
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    averagingBump_rOut_tendsto_zero hratio hf

/-- Differentiating an average of a Lipschitz function averages its almost everywhere derivative. -/
private lemma smoothAverage_deriv_lipschitz {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) (n : ℕ) (x : ℝ) :
    deriv (smoothAverage ((averagingBump n).normed volume) f) x =
      smoothAverage ((averagingBump n).normed volume) (deriv f) x := by
  let ρ : ℝ → ℝ := (averagingBump n).normed volume
  have hρint : Integrable ρ volume :=
    (averagingBump n).integrable_normed
  have hint (y : ℝ) :
      Integrable (fun t : ℝ => ρ t * f (y - t)) volume :=
    averagingBump_integrable_continuous hf.continuous n y
  have hF'_meas :
      AEStronglyMeasurable (fun t : ℝ => ρ t * deriv f (x - t)) volume :=
    hρint.aestronglyMeasurable.mul
      ((measurable_deriv f).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  have h_lip :
      ∀ᵐ t : ℝ, LipschitzOnWith (Real.nnabs (ρ t * (K : ℝ)))
        (fun y : ℝ => ρ t * f (y - t)) Set.univ := by
    refine Eventually.of_forall fun t => ?_
    have hlip : LipschitzWith (Real.nnabs (ρ t * (K : ℝ)))
        (fun y : ℝ => ρ t * f (y - t)) := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      have hdist :
          |f (y - t) - f (z - t)| ≤ (K : ℝ) * |y - z| := by
        have heq : (y - t) - (z - t) = y - z := by ring
        simpa only [Real.dist_eq, heq] using
          hf.dist_le_mul (y - t) (z - t)
      calc
        dist (ρ t * f (y - t)) (ρ t * f (z - t)) =
            |ρ t| * |f (y - t) - f (z - t)| := by
          rw [Real.dist_eq, ← mul_sub, abs_mul]
        _ ≤ |ρ t| * ((K : ℝ) * |y - z|) :=
          mul_le_mul_of_nonneg_left hdist (abs_nonneg (ρ t))
        _ = (Real.nnabs (ρ t * (K : ℝ)) : ℝ) * dist y z := by
          have hK : 0 ≤ (K : ℝ) := K.2
          simp [Real.coe_nnabs, abs_mul, abs_of_nonneg hK,
            Real.dist_eq, mul_assoc]
    exact hlip.lipschitzOnWith
  have hf_ae : ∀ᵐ y : ℝ, DifferentiableAt ℝ f y := by
    first
    | exact hf.ae_differentiableAt_real
    | exact hf.ae_differentiableAt
  have hshift_ae : ∀ᵐ t : ℝ, DifferentiableAt ℝ f (x - t) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant
      (volume : Measure ℝ) x).ae hf_ae
  have h_diff :
      ∀ᵐ t : ℝ, HasDerivAt (fun y : ℝ => ρ t * f (y - t))
        (ρ t * deriv f (x - t)) x := by
    filter_upwards [hshift_ae] with t ht
    have hshift : HasDerivAt (fun y : ℝ => y - t) 1 x :=
      (hasDerivAt_id x).sub_const t
    have hcomp :
        HasDerivAt (fun y : ℝ => f (y - t)) (deriv f (x - t)) x := by
      simpa only [Function.comp_def, one_smul] using
        ht.hasDerivAt.scomp x hshift
    exact hcomp.const_mul (ρ t)
  have hderiv :=
    hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := volume)
      (F := fun y t : ℝ => ρ t * f (y - t))
      (F' := fun t : ℝ => ρ t * deriv f (x - t))
      (bound := fun t : ℝ => ρ t * (K : ℝ))
      (s := Set.univ) (x₀ := x)
      (show (Set.univ : Set ℝ) ∈ 𝓝 x from Filter.univ_mem)
      (Eventually.of_forall fun y => (hint y).aestronglyMeasurable)
      (hint x) hF'_meas h_lip (hρint.mul_const (K : ℝ)) h_diff
  exact hderiv.2.deriv

/-- The derivatives of the normalized bump averages converge almost everywhere. -/
private lemma averagingBump_deriv_tendsto {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) :
    ∀ᵐ x, Tendsto
      (fun n => deriv (smoothAverage ((averagingBump n).normed volume) f) x)
      atTop (𝓝 (deriv f x)) := by
  have hb : ∀ x, deriv f x ∈ Icc (-(K : ℝ)) (K : ℝ) := by
    intro x
    exact abs_le.mp (lipschitz_abs_deriv_le hf x)
  have hlocal : LocallyIntegrable (deriv f) volume :=
    bounded_locallyIntegrable (measurable_deriv f) hb
  have hconv := averagingBump_ae_tendsto hlocal
  filter_upwards [hconv] with x hx
  simpa only [smoothAverage_deriv_lipschitz hf] using hx

/-- Normalized smooth bump kernels give smooth averages converging almost everywhere. -/
private lemma exists_bounded_averaging_kernels {m M : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc m M) :
    ∃ ρ : ℕ → ℝ → ℝ,
      (∀ n, Integrable (ρ n) volume) ∧
      (∀ n t, 0 ≤ ρ n t) ∧
      (∀ n, (∫ t : ℝ, ρ n t) = 1) ∧
      (∀ (n : ℕ) (t : ℝ), (1 : ℝ) / (n + 1) ≤ |t| → ρ n t = 0) ∧
      (∀ n x, Integrable (fun t : ℝ => ρ n t * f (x - t)) volume) ∧
      (∀ n, ContDiff ℝ ∞ (smoothAverage (ρ n) f)) ∧
      (∀ᵐ x, Tendsto (fun n => smoothAverage (ρ n) f x) atTop (𝓝 (f x))) := by
  have hlocal : LocallyIntegrable f volume := bounded_locallyIntegrable hf hb
  refine ⟨fun n => (averagingBump n).normed volume, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (averagingBump n).integrable_normed
  · intro n t
    exact (averagingBump n).nonneg_normed t
  · intro n
    exact (averagingBump n).integral_normed
  · intro n t ht
    by_contra hne
    have hm : t ∈ Function.support ((averagingBump n).normed volume) := hne
    rw [(averagingBump n).support_normed_eq] at hm
    have hlt : |t| < (1 : ℝ) / (n + 1) := by
      simpa [Metric.mem_ball, Real.dist_eq, averagingBump] using hm
    exact (not_lt_of_ge ht) hlt
  · intro n x
    exact smoothAverage_integrable
      (averagingBump n).integrable_normed
      (fun t => (averagingBump n).nonneg_normed t) hf hb x
  · intro n
    change ContDiff ℝ ∞
      ((averagingBump n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
    exact (averagingBump n).hasCompactSupport_normed.contDiff_convolution_left
      _ (averagingBump n).contDiff_normed hlocal
  · have hratio :
        ∀ᶠ n : ℕ in atTop,
          (averagingBump n).rOut ≤ (2 : ℝ) * (averagingBump n).rIn :=
      Eventually.of_forall fun n => by
        dsimp [averagingBump]
        linarith
    change ∀ᵐ x,
      Tendsto
        (fun n => ((averagingBump n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)
        atTop (𝓝 (f x))
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      averagingBump_rOut_tendsto_zero hratio hlocal

/-- A periodic Lipschitz function has smooth periodic approximations with the same Lipschitz constant that converge
uniformly, whose derivatives converge almost everywhere, and that vanish where the function vanishes nearby. -/
theorem exists_smooth_lipschitz {K : ℝ≥0} {L : ℝ} {f : ℝ → ℝ} (hf : LipschitzWith K f) (hp : ∀ x, f (x + L) = f x) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, g n (x + L) = g n x) ∧
      (∀ n x, |g n x - f x| ≤ K / (n + 1)) ∧ (∀ n x, |deriv (g n) x| ≤ K) ∧
      (∀ᵐ x, Tendsto (fun n => deriv (g n) x) atTop (𝓝 (deriv f x))) ∧
      ∀ (n : ℕ) (x : ℝ), (∀ y, |y - x| ≤ (1 : ℝ) / (n + 1) → f y = 0) → g n x = 0 := by
  let ρ : ℕ → ℝ → ℝ := fun n => (averagingBump n).normed volume
  have hρint (n : ℕ) : Integrable (ρ n) volume :=
    (averagingBump n).integrable_normed
  have hρnonneg (n : ℕ) (t : ℝ) : 0 ≤ ρ n t :=
    (averagingBump n).nonneg_normed t
  have hρmass (n : ℕ) : (∫ t : ℝ, ρ n t) = 1 :=
    (averagingBump n).integral_normed
  have hρsupport (n : ℕ) (t : ℝ)
      (ht : (1 : ℝ) / (n + 1) ≤ |t|) : ρ n t = 0 :=
    averagingBump_normed_eq_zero n t ht
  have hint (n : ℕ) (x : ℝ) :
      Integrable (fun t : ℝ => ρ n t * f (x - t)) volume :=
    averagingBump_integrable_continuous hf.continuous n x
  have hlocal : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (smoothAverage (ρ n) f) := by
    change ContDiff ℝ ∞
      ((averagingBump n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
    exact (averagingBump n).hasCompactSupport_normed.contDiff_convolution_left
      _ (averagingBump n).contDiff_normed hlocal
  have hlip (n : ℕ) : LipschitzWith K (smoothAverage (ρ n) f) :=
    smoothAverage_lipschitz (hρint n) (hρnonneg n) (hρmass n) hf (hint n)
  refine ⟨fun n => smoothAverage (ρ n) f, hsmooth, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    exact smoothAverage_periodic hp x
  · intro n x
    simpa only [mul_one_div] using
      (smoothAverage_sub_self_le
        (hρint n) (hρnonneg n) (hρmass n) (hρsupport n) hf (hint n) x)
  · intro n x
    exact lipschitz_abs_deriv_le (hlip n) x
  · exact averagingBump_deriv_tendsto hf
  · intro n x hconst
    exact smoothAverage_eq_const (hρmass n) (hρsupport n) hconst

/-- A measurable periodic function with values in `[m, M]` has smooth periodic approximations with values in `[m, M]` that
converge almost everywhere, and that are constant where the function is constant nearby. -/
theorem exists_smooth_bounded {m M L : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc m M)
    (hp : ∀ x, f (x + L) = f x) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, g n (x + L) = g n x) ∧ (∀ n x, g n x ∈ Icc m M) ∧
      (∀ᵐ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      ∀ (n : ℕ) (x r : ℝ), (∀ y, |y - x| ≤ (1 : ℝ) / (n + 1) → f y = r) → g n x = r := by
  obtain ⟨ρ, hρint, hρnonneg, hρmass, hρsupport, hint, hsmooth, hconv⟩ :=
    exists_bounded_averaging_kernels hf hb
  refine ⟨fun n => smoothAverage (ρ n) f, hsmooth, ?_, ?_, hconv, ?_⟩
  · intro n x
    exact smoothAverage_periodic hp x
  · intro n x
    exact smoothAverage_mem_Icc
      (hρint n) (hρnonneg n) (hρmass n) hb x (hint n x)
  · intro n x r hconst
    exact smoothAverage_eq_const (hρmass n) (hρsupport n) hconst

end PlasmaEnergy

end
