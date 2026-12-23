-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.TheoremThree
public import PlasmaEnergy.Enthalpy
public import PlasmaEnergy.Pointwise

public section

/-!
# Theorem 4 (b): long lines can release energy

The curve of the proof consists of four straight pieces. The line at the height `a` rises (or falls) to the height `z`,
stays there for a fixed fraction of its length with the change of volume `J₁`, returns to the height `a`, and closes with a
velocity that is slightly different from that of the equilibrium. The gain grows in proportion to the length of the line,
and the cost of the two ends of the raised part does not depend on this length.
-/

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace PlasmaEnergy

namespace LongLines

/-! ## Piecewise linear functions -/

/-- The time spent between `u` and `v` until the time `t`: `0` before `u`, `t - u` between `u` and `v`, and `v - u`
after `v`. -/
def step (u v t : ℝ) : ℝ := max 0 (min (t - u) (v - u))

theorem step_of_le {u v t : ℝ} (huv : u ≤ v) (h : t ≤ u) : step u v t = 0 := by
  unfold step
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

theorem step_of_mem {u v t : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) : step u v t = t - u := by
  unfold step
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem step_of_ge {u v t : ℝ} (huv : u ≤ v) (h : v ≤ t) : step u v t = v - u := by
  unfold step
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem step_nonneg (u v t : ℝ) : 0 ≤ step u v t := le_max_left _ _

theorem step_le {u v : ℝ} (huv : u ≤ v) (t : ℝ) : step u v t ≤ v - u :=
  max_le (by linarith) (min_le_right _ _)

@[fun_prop]
theorem continuous_step (u v : ℝ) : Continuous (step u v) := by
  unfold step
  fun_prop

theorem hasDerivAt_step_mem {u v t : ℝ} (h : t ∈ Ioo u v) : HasDerivAt (step u v) 1 t :=
  ((hasDerivAt_id t).sub_const u).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with r hr using step_of_mem hr.1.le hr.2.le)

theorem hasDerivAt_step_lt {u v t : ℝ} (huv : u ≤ v) (h : t < u) : HasDerivAt (step u v) 0 t :=
  (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds h] with r hr using step_of_le huv (le_of_lt hr))

theorem hasDerivAt_step_gt {u v t : ℝ} (huv : u ≤ v) (h : v < t) : HasDerivAt (step u v) 0 t :=
  (hasDerivAt_const t (v - u)).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds h] with r hr using step_of_ge huv (le_of_lt hr))

section Piecewise

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- A function that agrees with three smooth functions on three consecutive intervals is piecewise smooth. The values at
the two points between the intervals are arbitrary. -/
theorem piecewiseSmooth_three {f g₁ g₂ g₃ : ℝ → F} {u v : ℝ} (s₁ : ContDiff ℝ ∞ g₁)
    (s₂ : ContDiff ℝ ∞ g₂) (s₃ : ContDiff ℝ ∞ g₃) (h₁ : ∀ t < u, f t = g₁ t) (h₂ : ∀ t ∈ Ioo u v, f t = g₂ t)
    (h₃ : ∀ t > v, f t = g₃ t) : PiecewiseSmooth T f := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · rcases lt_or_ge t u with h | h
    · refine ⟨g₁, s₁, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr using h₁ r hr
    rcases lt_or_ge t v with h' | h'
    · refine ⟨g₂, s₂, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT h'] with r hr using h₂ r ⟨h.trans_lt hr.1, hr.2⟩
    · refine ⟨g₃, s₃, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using h₃ r (lt_of_le_of_lt h' hr)
  · rcases lt_or_ge v t with h | h
    · refine ⟨g₃, s₃, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr using h₃ r hr
    rcases lt_or_ge u t with h' | h'
    · refine ⟨g₂, s₂, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h'] with r hr using h₂ r ⟨hr.1, hr.2.trans_le h⟩
    · refine ⟨g₁, s₁, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using h₁ r (lt_of_lt_of_le hr h')

theorem piecewiseSmooth_const (y : F) : PiecewiseSmooth T fun _ => y :=
  ⟨fun _ _ => ⟨fun _ => y, contDiff_const, Filter.Eventually.of_forall fun _ => rfl⟩,
    fun _ _ => ⟨fun _ => y, contDiff_const, Filter.Eventually.of_forall fun _ => rfl⟩⟩

theorem piecewiseSmooth_add {f g : ℝ → F} (hf : PiecewiseSmooth T f) (hg : PiecewiseSmooth T g) :
    PiecewiseSmooth T fun t => f t + g t := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨f', h1, h2⟩ := hf.1 t ht
    obtain ⟨g', h3, h4⟩ := hg.1 t ht
    refine ⟨fun r => f' r + g' r, h1.add h3, ?_⟩
    filter_upwards [h2, h4] with r h5 h6
    rw [h5, h6]
  · obtain ⟨f', h1, h2⟩ := hf.2 t ht
    obtain ⟨g', h3, h4⟩ := hg.2 t ht
    refine ⟨fun r => f' r + g' r, h1.add h3, ?_⟩
    filter_upwards [h2, h4] with r h5 h6
    rw [h5, h6]

theorem piecewiseSmooth_step_smul {u v : ℝ} (huv : u ≤ v) (y : F) : PiecewiseSmooth T fun t => step u v t • y := by
  refine piecewiseSmooth_three (g₁ := fun _ => (0 : ℝ) • y) (g₂ := fun t => (t - u) • y) (g₃ := fun _ => (v - u) • y)
    (u := u) (v := v) contDiff_const ((contDiff_id.sub contDiff_const).smul contDiff_const) contDiff_const ?_ ?_ ?_
  · intro t ht
    simp only [step_of_le huv ht.le]
  · intro t ht
    simp only [step_of_mem ht.1.le ht.2.le]
  · intro t ht
    simp only [step_of_ge huv (le_of_lt ht)]

end Piecewise

/-- If a function agrees inside an interval with a function that is continuous on the closed interval, and if it is bounded
above by `C`, it is integrable and its integral is at most `C` times the length. -/
theorem integral_piece_le {f h : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v) (hc : ContinuousOn h (Icc u v))
    (hf : ∀ t ∈ Ioo u v, f t = h t) (hC : ∀ t ∈ Icc u v, h t ≤ C) :
    IntervalIntegrable f volume u v ∧ ∫ t in u..v, f t ≤ (v - u) * C := by
  have h1 : IntervalIntegrable h volume u v := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le huv]
  have h2 : ∀ᵐ t ∂volume.restrict (uIoc u v), h t = f t := by
    rw [uIoc_of_le huv, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hf t ht).symm
  have h3 : ∫ t in u..v, f t = ∫ t in u..v, h t := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
    rw [uIoc_of_le huv] at h2
    exact (integral_congr_ae h2).symm
  refine ⟨h1.congr_ae h2, ?_⟩
  rw [h3]
  have h4 := intervalIntegral.integral_mono_on huv h1 (intervalIntegrable_const (c := C)) hC
  simpa using h4

/-! ## The line and the curve -/

/-- The field line at the height `a`, where the field has the strength `B`. -/
def line (B a t : ℝ) : Space := !₂[0, 0, a] + t • !₂[B, 0, 0]

/-- The curve of the proof: from the height `a` to the height `z` for `0 ≤ t ≤ 1`, along the height `z` for
`1 ≤ t ≤ 1 + n`, back to the height `a` for `1 + n ≤ t ≤ 2 + n`, and along the height `a` until `T`. -/
def curve (B a z J₁ κ n T t : ℝ) : Space :=
  !₂[0, 0, a] + (step 0 1 t • !₂[B, 0, z - a] + step 1 (1 + n) t • !₂[B * J₁, 0, 0]
    + step (1 + n) (2 + n) t • !₂[B, 0, a - z] + step (2 + n) T t • !₂[B + κ, 0, 0])

/-- The change of volume along the curve: `J₁` along the height `z`, and `1` elsewhere. -/
def jac (J₁ n t : ℝ) : ℝ := if 1 < t ∧ t < 1 + n then J₁ else 1

variable {B a z J₁ κ n T t H : ℝ}

theorem line_height : line B a t 2 = a := by simp [line]

theorem curve_height : curve B a z J₁ κ n T t 2 = a + (step 0 1 t - step (1 + n) (2 + n) t) * (z - a) := by
  simp [curve]
  ring

theorem continuous_line : Continuous (line B a) := by
  unfold line
  fun_prop

theorem continuous_curve : Continuous (curve B a z J₁ κ n T) := by
  unfold curve
  fun_prop

theorem curve_height_mem (ha : a ∈ Icc 0 H) (hz : z ∈ Icc 0 H) (hn : 0 ≤ n) :
    curve B a z J₁ κ n T t 2 ∈ Icc 0 H := by
  have h : 0 ≤ step 0 1 t - step (1 + n) (2 + n) t ∧ step 0 1 t - step (1 + n) (2 + n) t ≤ 1 := by
    have h1 := step_nonneg 0 1 t
    have h2 := step_le zero_le_one t
    have h3 := step_nonneg (1 + n) (2 + n) t
    have h4 := step_le (show 1 + n ≤ 2 + n by linarith) t
    rcases le_total t (1 + n) with h | h
    · rw [step_of_le (by linarith) h]
      constructor <;> linarith
    · rw [step_of_ge zero_le_one (by linarith : (1 : ℝ) ≤ t)]
      constructor <;> linarith
  rw [curve_height]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hz1, hz2⟩ := hz
  constructor
  · nlinarith [mul_nonneg h1 hz1, mul_nonneg (sub_nonneg.2 h2) ha1]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hz2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha2)]

theorem hasDerivAt_curve {d₁ d₂ d₃ d₄ : ℝ} (h₁ : HasDerivAt (step 0 1) d₁ t) (h₂ : HasDerivAt (step 1 (1 + n)) d₂ t)
    (h₃ : HasDerivAt (step (1 + n) (2 + n)) d₃ t) (h₄ : HasDerivAt (step (2 + n) T) d₄ t) :
    HasDerivAt (curve B a z J₁ κ n T) (d₁ • !₂[B, 0, z - a] + d₂ • !₂[B * J₁, 0, 0] + d₃ • !₂[B, 0, a - z]
      + d₄ • !₂[B + κ, 0, 0]) t :=
  ((((h₁.smul_const _).add (h₂.smul_const _)).add (h₃.smul_const _)).add (h₄.smul_const _)).const_add _

theorem deriv_curve_one (hn : 0 ≤ n) (hT : 2 + n ≤ T) (ht : t ∈ Ioo 0 1) :
    deriv (curve B a z J₁ κ n T) t = !₂[B, 0, z - a] := by
  rw [(hasDerivAt_curve (hasDerivAt_step_mem ht) (hasDerivAt_step_lt (by linarith) ht.2)
    (hasDerivAt_step_lt (by linarith) (by linarith [ht.2])) (hasDerivAt_step_lt hT (by linarith [ht.2]))).deriv]
  simp

theorem deriv_curve_two (hT : 2 + n ≤ T) (ht : t ∈ Ioo 1 (1 + n)) :
    deriv (curve B a z J₁ κ n T) t = !₂[B * J₁, 0, 0] := by
  rw [(hasDerivAt_curve (hasDerivAt_step_gt zero_le_one ht.1) (hasDerivAt_step_mem ht)
    (hasDerivAt_step_lt (by linarith) ht.2) (hasDerivAt_step_lt hT (by linarith [ht.2]))).deriv]
  simp

theorem deriv_curve_three (hn : 0 ≤ n) (hT : 2 + n ≤ T) (ht : t ∈ Ioo (1 + n) (2 + n)) :
    deriv (curve B a z J₁ κ n T) t = !₂[B, 0, a - z] := by
  rw [(hasDerivAt_curve (hasDerivAt_step_gt zero_le_one (by linarith [ht.1]))
    (hasDerivAt_step_gt (by linarith) ht.1) (hasDerivAt_step_mem ht) (hasDerivAt_step_lt hT ht.2)).deriv]
  simp

theorem deriv_curve_four (hn : 0 ≤ n) (ht : t ∈ Ioo (2 + n) T) :
    deriv (curve B a z J₁ κ n T) t = !₂[B + κ, 0, 0] := by
  rw [(hasDerivAt_curve (hasDerivAt_step_gt zero_le_one (by linarith [ht.1]))
    (hasDerivAt_step_gt (by linarith) (by linarith [ht.1])) (hasDerivAt_step_gt (by linarith) ht.1)
    (hasDerivAt_step_mem ht)).deriv]
  simp

theorem piecewiseSmooth_curve {T' : ℝ} (hn : 0 ≤ n) (hT : 2 + n ≤ T) :
    PiecewiseSmooth T' (curve B a z J₁ κ n T) :=
  piecewiseSmooth_add (piecewiseSmooth_const _) (piecewiseSmooth_add (piecewiseSmooth_add (piecewiseSmooth_add
    (piecewiseSmooth_step_smul zero_le_one _) (piecewiseSmooth_step_smul (by linarith) _))
    (piecewiseSmooth_step_smul (by linarith) _)) (piecewiseSmooth_step_smul hT _))

theorem piecewiseSmooth_jac {T' : ℝ} : PiecewiseSmooth T' (jac J₁ n) := by
  refine piecewiseSmooth_three (g₁ := fun _ => 1) (g₂ := fun _ => J₁) (g₃ := fun _ => 1) (u := 1) (v := 1 + n)
    contDiff_const contDiff_const contDiff_const (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · exact ite_eq_right fun h => lt_asymm h.1 ht
  · exact ite_eq_left ht
  · exact ite_eq_right fun h => lt_asymm h.2 ht

theorem curve_sub (hn : 0 ≤ n) (hT : 2 + n ≤ T)
    (hκ : 2 * B + n * (B * J₁) + (T - (2 + n)) * (B + κ) = T * B) :
    curve B a z J₁ κ n T T - curve B a z J₁ κ n T 0 = line B a T - line B a 0 := by
  have h1 : step 0 1 T = 1 := by rw [step_of_ge zero_le_one (by linarith)]; ring
  have h2 : step 1 (1 + n) T = n := by rw [step_of_ge (by linarith) (by linarith)]; ring
  have h3 : step (1 + n) (2 + n) T = 1 := by rw [step_of_ge (by linarith) hT]; ring
  have h4 : step (2 + n) T T = T - (2 + n) := step_of_ge hT le_rfl
  have k1 : step 0 1 0 = 0 := step_of_le zero_le_one le_rfl
  have k2 : step 1 (1 + n) 0 = 0 := step_of_le (by linarith) zero_le_one
  have k3 : step (1 + n) (2 + n) 0 = 0 := step_of_le (by linarith) (by linarith)
  have k4 : step (2 + n) T 0 = 0 := step_of_le hT (by linarith)
  simp only [curve, line, h1, h2, h3, h4, k1, k2, k3, k4]
  ext i
  fin_cases i <;> simp
  linarith

/-! ## The layer -/

section Layer

variable {g : Gas} {s p ρ : ℝ → ℝ} {b : ℝ → Space} {γ gr L₀ L₁ : ℝ}

theorem norm_sq_vec (x y : ℝ) : ‖(!₂[x, 0, y] : Space)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- The total pressure is a continuous function of the height. -/
theorem continuousOn_total (hP : (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium) :
    ContinuousOn (fun y => p y + ‖b y‖ ^ 2 / 2) (Icc 0 H) := by
  have hι : Continuous fun y : ℝ => (!₂[0, 0, y] : Space) := by fun_prop
  have hm : MapsTo (fun y : ℝ => (!₂[0, 0, y] : Space)) (Icc 0 H) (stratified g s p ρ b gr H L₀ L₁).region.carrier :=
    fun y hy => hy
  have h1 : ContinuousOn (fun y => p y) (Icc 0 H) := hP.smooth_pressure.continuousOn.comp hι.continuousOn hm
  have h2 : ContinuousOn (fun y => b y) (Icc 0 H) := hP.smooth_field.continuousOn.comp hι.continuousOn hm
  exact h1.add ((h2.norm.pow 2).div_const 2)

/-- The function `w` for the ideal gas in the layer. -/
theorem w_eq (hγ : 1 < γ) (hg : g.IsIdeal γ) (hP : (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium) {c x v : Space}
    {J : ℝ} (hc : c 2 ∈ Icc 0 H) (hJ : 0 < J) :
    (stratified g s p ρ b gr H L₀ L₁).w c x v J = p (c 2) * (J ^ (1 - γ) - 1) / (γ - 1)
      + ρ (c 2) * (gr * x 2 - gr * c 2) + (‖v‖ ^ 2 / J - ‖b (c 2)‖ ^ 2) / 2
      + (p (x 2) + ‖b (x 2)‖ ^ 2 / 2) * J - (p (c 2) + ‖b (c 2)‖ ^ 2 / 2) := by
  have h := Pointwise.density_mul_energy_sub (P := stratified g s p ρ b gr H L₀ L₁) hγ hg hP (a := c) hc hJ
  rw [Plasma.w, h]
  rfl

/-- The line at the height `a` closes after one period. -/
theorem isLine_line (h₀ : 0 < L₀) (hB : 0 < B) (ha : a ∈ Icc 0 H) (hBa : b a = !₂[B, 0, 0]) :
    (stratified g s p ρ b gr H L₀ L₁).IsLine (line B a) (L₀ / B) := by
  have hmem : ∀ t, line B a t ∈ (stratified g s p ρ b gr H L₀ L₁).region.carrier := fun t => by
    show 0 ≤ line B a t 2 ∧ line B a t 2 ≤ H
    rw [line_height]
    exact ha
  have hsub : ∀ t, line B a t - line B a 0 = !₂[t * B, 0, 0] := fun t => by
    ext i
    fin_cases i <;> simp [line]
  refine ⟨div_pos h₀ hB, fun t _ => hmem t, fun t _ => ?_, fun t _ => notMem_empty _,
    Or.inr ⟨notMem_empty _, ?_, fun t ht h => ?_⟩⟩
  · have h1 : (stratified g s p ρ b gr H L₀ L₁).field (line B a t) = !₂[B, 0, 0] := by
      show b (line B a t 2) = _
      rw [line_height, hBa]
    have h2 : HasDerivAt (line B a) ((1 : ℝ) • !₂[B, 0, 0]) t := ((hasDerivAt_id t).smul_const _).const_add _
    rw [h1]
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  · rw [hsub, div_mul_cancel₀ _ hB.ne']
    exact mem_layer_periods.2 ⟨1, 0, by simp⟩
  · rw [hsub] at h
    obtain ⟨m, k, hmk⟩ := mem_layer_periods.1 h
    have h0 := congrArg (fun x : Space => x 0) hmk
    simp at h0
    have h1 : 0 < t * B := mul_pos ht.1 hB
    have h2 : t * B < L₀ := (lt_div_iff₀ hB).1 ht.2
    rw [h0] at h1 h2
    have h3 : (0 : ℝ) < m := pos_of_mul_pos_left h1 h₀.le
    have h4 : (m : ℝ) < 1 := by nlinarith
    have h5 : (0 : ℤ) < m := by exact_mod_cast h3
    have h6 : m < (1 : ℤ) := by exact_mod_cast h4
    omega

/-- The curve and the change of volume are admitted. -/
theorem isCompetitor_curve (ha : a ∈ Icc 0 H) (hz : z ∈ Icc 0 H) (hJ : 0 < J₁) (hn : 0 ≤ n) (hT : 2 + n ≤ T)
    (hκ : 2 * B + n * (B * J₁) + (T - (2 + n)) * (B + κ) = T * B) :
    (stratified g s p ρ b gr H L₀ L₁).IsCompetitor (line B a) T (curve B a z J₁ κ n T) (jac J₁ n) := by
  refine ⟨⟨fun r t => (1 - r) • line B a t + r • curve B a z J₁ κ n T t, ?_, fun r hr t _ => ?_, fun t _ => ?_,
    fun r _ => ⟨?_, fun h => absurd h (notMem_empty _)⟩⟩, piecewiseSmooth_curve hn hT, piecewiseSmooth_jac,
    min 1 J₁, lt_min one_pos hJ, max 1 J₁, fun t _ => ?_⟩
  · have h1 : Continuous (line B a) := continuous_line
    have h2 : Continuous (curve B a z J₁ κ n T) := continuous_curve
    exact Continuous.continuousOn (by fun_prop)
  · have h1 : line B a t ∈ (layer L₀ L₁ H ∅).carrier := by
      show 0 ≤ line B a t 2 ∧ line B a t 2 ≤ H
      rw [line_height]
      exact ha
    have h2 : curve B a z J₁ κ n T t ∈ (layer L₀ L₁ H ∅).carrier := curve_height_mem ha hz hn
    exact convex_layer h1 h2 (sub_nonneg.2 hr.2) hr.1 (by ring)
  · constructor <;> simp
  · have h1 := curve_sub (a := a) (z := z) hn hT hκ
    calc (1 - r) • line B a T + r • curve B a z J₁ κ n T T - ((1 - r) • line B a 0 + r • curve B a z J₁ κ n T 0)
        = (1 - r) • (line B a T - line B a 0) + r • (curve B a z J₁ κ n T T - curve B a z J₁ κ n T 0) := by module
      _ = line B a T - line B a 0 := by rw [h1]; module
  · unfold jac
    split_ifs
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- The energy of the curve: the two ends of the raised part cost at most `C` each, the raised part contributes in proportion
to its length `n`, and the rest contributes `B κ + κ²/2` for each unit of time. -/
theorem lineEnergy_curve_le (hγ : 1 < γ) (hg : g.IsIdeal γ) (hP : (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium)
    (ha : a ∈ Icc 0 H) (hz : z ∈ Icc 0 H) (hBa : b a = !₂[B, 0, 0]) (hJ : 0 < J₁) (hn : 0 ≤ n) (hT : 2 + n ≤ T)
    {C : ℝ} (hC : ∀ y ∈ Icc 0 H,
      ρ a * (gr * y - gr * a) + (z - a) ^ 2 / 2 + (p y + ‖b y‖ ^ 2 / 2) - (p a + B ^ 2 / 2) ≤ C) :
    (stratified g s p ρ b gr H L₀ L₁).lineEnergy (line B a) T (curve B a z J₁ κ n T) (jac J₁ n) ≤
      2 * C + n * (p a * (J₁ ^ (1 - γ) - 1) / (γ - 1) + ρ a * (gr * z - gr * a)
        + (p z + ‖b z‖ ^ 2 / 2 - B ^ 2 / 2) * J₁ - p a + B ^ 2 * (J₁ - 1))
      + (T - (2 + n)) * (B * κ + κ ^ 2 / 2) := by
  have hBn : ‖b a‖ ^ 2 = B ^ 2 := by rw [hBa, norm_sq_vec]; ring
  have hw : ∀ (t : ℝ) (x v : Space) (J : ℝ), 0 < J → (stratified g s p ρ b gr H L₀ L₁).w (line B a t) x v J =
      p a * (J ^ (1 - γ) - 1) / (γ - 1) + ρ a * (gr * x 2 - gr * a) + (‖v‖ ^ 2 / J - B ^ 2) / 2
        + (p (x 2) + ‖b (x 2)‖ ^ 2 / 2) * J - (p a + B ^ 2 / 2) := fun t x v J hJ' => by
    rw [w_eq hγ hg hP (by rw [line_height]; exact ha) hJ', line_height, hBn]
  have hleg : ContinuousOn (fun t => ρ a * (gr * curve B a z J₁ κ n T t 2 - gr * a) + (z - a) ^ 2 / 2
      + (p (curve B a z J₁ κ n T t 2) + ‖b (curve B a z J₁ κ n T t 2)‖ ^ 2 / 2) - (p a + B ^ 2 / 2)) univ := by
    have h1 : ContinuousOn (fun y => ρ a * (gr * y - gr * a) + (z - a) ^ 2 / 2 + (p y + ‖b y‖ ^ 2 / 2)
        - (p a + B ^ 2 / 2)) (Icc 0 H) := by
      have h2 := continuousOn_total hP
      have h3 : Continuous fun y => ρ a * (gr * y - gr * a) + (z - a) ^ 2 / 2 := by fun_prop
      exact (h3.continuousOn.add h2).sub continuousOn_const
    have h4 : Continuous fun t => curve B a z J₁ κ n T t 2 := by
      have h5 : Continuous (curve B a z J₁ κ n T) := continuous_curve
      fun_prop
    exact h1.comp h4.continuousOn fun t _ => curve_height_mem ha hz hn
  set f : ℝ → ℝ := fun t => (stratified g s p ρ b gr H L₀ L₁).w (line B a t) (curve B a z J₁ κ n T t)
    (deriv (curve B a z J₁ κ n T) t) (jac J₁ n t) with hf
  obtain ⟨i1, e1⟩ := integral_piece_le (f := f) zero_le_one (hleg.mono (subset_univ (Icc 0 1)))
    (fun t ht => by
      have hj : jac J₁ n t = 1 := ite_eq_right fun h => lt_asymm h.1 ht.2
      simp only [hf, hj, deriv_curve_one hn hT ht, hw _ _ _ _ one_pos, norm_sq_vec, Real.one_rpow]
      ring)
    (fun t _ => hC _ (curve_height_mem ha hz hn))
  obtain ⟨i2, e2⟩ := integral_piece_le (f := f) (u := 1) (v := 1 + n) (h := fun _ =>
      p a * (J₁ ^ (1 - γ) - 1) / (γ - 1) + ρ a * (gr * z - gr * a)
        + (p z + ‖b z‖ ^ 2 / 2 - B ^ 2 / 2) * J₁ - p a + B ^ 2 * (J₁ - 1)) (by linarith) continuousOn_const
    (fun t ht => by
      have hj : jac J₁ n t = J₁ := ite_eq_left ht
      have hh : curve B a z J₁ κ n T t 2 = z := by
        rw [curve_height, step_of_ge zero_le_one ht.1.le, step_of_le (by linarith) ht.2.le]
        ring
      simp only [hf, hj, deriv_curve_two hT ht, hw _ _ _ _ hJ, norm_sq_vec, hh]
      field_simp
      ring)
    (fun t _ => le_rfl)
  obtain ⟨i3, e3⟩ := integral_piece_le (f := f) (u := 1 + n) (v := 2 + n) (by linarith)
    (hleg.mono (subset_univ _))
    (fun t ht => by
      have hj : jac J₁ n t = 1 := ite_eq_right fun h => lt_asymm h.2 ht.1
      simp only [hf, hj, deriv_curve_three hn hT ht, hw _ _ _ _ one_pos, norm_sq_vec, Real.one_rpow]
      ring)
    (fun t _ => hC _ (curve_height_mem ha hz hn))
  obtain ⟨i4, e4⟩ := integral_piece_le (f := f) (h := fun _ => B * κ + κ ^ 2 / 2) hT continuousOn_const
    (fun t ht => by
      have hj : jac J₁ n t = 1 := ite_eq_right fun h => by linarith [h.2, ht.1]
      have hh : curve B a z J₁ κ n T t 2 = a := by
        rw [curve_height, step_of_ge zero_le_one (by linarith [ht.1]), step_of_ge (by linarith) ht.1.le]
        ring
      simp only [hf, hj, deriv_curve_four hn ht, hw _ _ _ _ one_pos, norm_sq_vec, hh, hBn, Real.one_rpow]
      ring)
    (fun t _ => le_rfl)
  have hsum : (stratified g s p ρ b gr H L₀ L₁).lineEnergy (line B a) T (curve B a z J₁ κ n T) (jac J₁ n) =
      (∫ t in (0 : ℝ)..1, f t) + (∫ t in (1 : ℝ)..(1 + n), f t) + (∫ t in (1 + n)..(2 + n), f t)
        + ∫ t in (2 + n)..T, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4]
    rfl
  rw [hsum]
  linarith

end Layer

end LongLines

/-- The curve of the proof: if the criterion fails, a long line has an admitted curve of negative energy. -/
theorem stratified_not_lineStable {g : Gas} {s p ρ : ℝ → ℝ} {b : ℝ → Space} {γ gr H : ℝ} (hH : 0 < H) (hγ : 1 < γ)
    (hgr : 0 < gr) (hg : g.IsIdeal γ)
    (hP : ∀ L₀ > 0, ∀ L₁ > 0, (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium)
    (hb : ∀ z ∈ Icc 0 H, 0 < b z 0 ∧ b z 1 = 0 ∧ b z 2 = 0)
    (hG : ∃ a ∈ Icc 0 H, ∃ z ∈ Icc 0 H, p z + ‖b z‖ ^ 2 / 2 < movedPressure γ gr p ρ a z + ‖b a‖ ^ 2 / 2) :
    ∃ L > 0, ∀ L₀ ≥ L, ∀ L₁ > 0, ¬(stratified g s p ρ b gr H L₀ L₁).LineStable := by
  obtain ⟨a, ha, z, hz, haz⟩ := hG
  have hP₁ := hP 1 one_pos 1 one_pos
  obtain ⟨hB, hb1, hb2⟩ := hb a ha
  set B : ℝ := b a 0 with hBdef
  have hBa : b a = !₂[B, 0, 0] := by
    ext i
    fin_cases i <;> simp [hBdef, hb1, hb2]
  have hBn : ‖b a‖ ^ 2 = B ^ 2 := by rw [hBa, LongLines.norm_sq_vec]; ring
  have hp : 0 < p a := hP₁.pressure_pos !₂[0, 0, a] ha
  -- the energy per unit length of the raised part
  obtain ⟨J₁, hJ, hV⟩ := Enthalpy.tube_neg (γ := γ) (p := p a) (Q := p z + ‖b z‖ ^ 2 / 2 - B ^ 2 / 2)
    (σ := -(ρ a * gr * (z - a))) hγ hp (by
      have h1 : 1 + (γ - 1) / γ * (-(ρ a * gr * (z - a)) / p a) = 1 - (γ - 1) / γ * (ρ a * gr * (z - a) / p a) := by
        ring
      rw [h1]
      rw [hBn, movedPressure] at haz
      linarith)
  set V : ℝ := p a * (J₁ ^ (1 - γ) - 1) / (γ - 1) + (p z + ‖b z‖ ^ 2 / 2 - B ^ 2 / 2) * J₁ - p a
    - -(ρ a * gr * (z - a)) with hVdef
  -- the cost of an end of the raised part
  obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ Icc 0 H,
      ρ a * (gr * y - gr * a) + (z - a) ^ 2 / 2 + (p y + ‖b y‖ ^ 2 / 2) - (p a + B ^ 2 / 2) ≤ C := by
    have h1 : ContinuousOn (fun y => ρ a * (gr * y - gr * a) + (z - a) ^ 2 / 2 + (p y + ‖b y‖ ^ 2 / 2)
        - (p a + B ^ 2 / 2)) (Icc 0 H) := by
      have h3 : Continuous fun y => ρ a * (gr * y - gr * a) + (z - a) ^ 2 / 2 := by fun_prop
      exact (h3.continuousOn.add (LongLines.continuousOn_total hP₁)).sub continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
    exact ⟨C, fun y hy => (le_abs_self _).trans (hC y hy)⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  -- the fraction of the length that is raised
  set N : ℝ := B ^ 2 * (1 - J₁) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 4 ∧ m * N ≤ -V / 2 := by
    have h1 : 0 < -V / (2 * (N + 1)) := div_pos (by linarith) (by positivity)
    refine ⟨min (1 / 4) (-V / (2 * (N + 1))), lt_min (by norm_num) h1, min_le_left _ _, ?_⟩
    calc min (1 / 4) (-V / (2 * (N + 1))) * N ≤ -V / (2 * (N + 1)) * (N + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hN0 h1.le
      _ = -V / 2 := by field_simp
  have hmV : 0 < m * -V := mul_pos hm0 (by linarith)
  refine ⟨B * (8 + 4 * max C 0 / (m * -V)), by positivity, fun L₀ hL₀ L₁ hL₁ hstable => ?_⟩
  have h₀ : 0 < L₀ := lt_of_lt_of_le (by positivity) hL₀
  set T : ℝ := L₀ / B with hTdef
  have hT : 8 + 4 * max C 0 / (m * -V) ≤ T := by
    rw [hTdef, le_div_iff₀ hB]
    linarith
  have hT8 : 8 ≤ T := le_trans (by linarith [div_nonneg (mul_nonneg zero_le_four hC0) hmV.le]) hT
  have hTV : 4 * max C 0 < T * (m * -V) := by
    have h1 := mul_le_mul_of_nonneg_right hT hmV.le
    rw [add_mul, div_mul_cancel₀ _ hmV.ne'] at h1
    linarith
  set n : ℝ := m * T with hn
  have hn0 : 0 ≤ n := by positivity
  have hnT : n ≤ T / 4 := by nlinarith
  have hR : T / 2 ≤ T - (2 + n) := by linarith
  have hR0 : 0 < T - (2 + n) := by linarith
  set κ : ℝ := B * n * (1 - J₁) / (T - (2 + n)) with hκ
  have hκR : (T - (2 + n)) * κ = B * n * (1 - J₁) := by
    rw [hκ]
    field_simp
  have hle := LongLines.lineEnergy_curve_le (κ := κ) hγ hg (hP L₀ h₀ L₁ hL₁) ha hz hBa hJ hn0 (by linarith : 2 + n ≤ T)
    (fun y hy => (hC y hy).trans (le_max_left C 0))
  have hnonneg := hstable _ _ (LongLines.isLine_line h₀ hB ha hBa) _ _
    (LongLines.isCompetitor_curve (κ := κ) (z := z) ha hz hJ hn0 (by linarith : 2 + n ≤ T) (by linarith))
  -- the cost of the rest of the line
  have hrest : (T - (2 + n)) * (κ ^ 2 / 2) ≤ n * (-V / 2) := by
    have h1 : (T - (2 + n)) * (κ ^ 2 / 2) * (T - (2 + n)) = N * n ^ 2 / 2 := by
      calc (T - (2 + n)) * (κ ^ 2 / 2) * (T - (2 + n)) = ((T - (2 + n)) * κ) ^ 2 / 2 := by ring
        _ = N * n ^ 2 / 2 := by rw [hκR, hN]; ring
    have h2 : N * n ^ 2 / 2 ≤ n * (-V / 2) * (T / 2) := by
      have h3 : N * n ^ 2 / 2 = m * N * (n * T / 2) := by rw [hn]; ring
      have h4 : m * N * (n * T / 2) ≤ -V / 2 * (n * T / 2) := mul_le_mul_of_nonneg_right hm2 (by positivity)
      calc N * n ^ 2 / 2 ≤ -V / 2 * (n * T / 2) := h3 ▸ h4
        _ = n * (-V / 2) * (T / 2) := by ring
    have h5 : n * (-V / 2) * (T / 2) ≤ n * (-V / 2) * (T - (2 + n)) :=
      mul_le_mul_of_nonneg_left hR (mul_nonneg hn0 (by linarith))
    exact le_of_mul_le_mul_right (h1 ▸ h2.trans h5) hR0
  have hfin : 2 * max C 0 + n * (p a * (J₁ ^ (1 - γ) - 1) / (γ - 1) + ρ a * (gr * z - gr * a)
        + (p z + ‖b z‖ ^ 2 / 2 - B ^ 2 / 2) * J₁ - p a + B ^ 2 * (J₁ - 1))
      + (T - (2 + n)) * (B * κ + κ ^ 2 / 2) = 2 * max C 0 + n * V + (T - (2 + n)) * (κ ^ 2 / 2) := by
    have h1 : (T - (2 + n)) * (B * κ + κ ^ 2 / 2) = B * ((T - (2 + n)) * κ) + (T - (2 + n)) * (κ ^ 2 / 2) := by ring
    rw [h1, hκR, hVdef]
    ring
  have hTV' : T * (m * -V) = -(n * V) := by rw [hn]; ring
  rw [hfin] at hle
  linarith

/-- **Theorem 4 (b).** Let an ideal gas with `γ > 1` be in equilibrium in constant gravity that points downwards
(`gr > 0`) and in a field in the direction of the first axis. If `p_a(z) + B₀(a)²/2 ≤ P₀(z)` fails for some pair of
heights, then for every sufficiently long period along the field there are admissible states of lower energy,
whatever the other period is. -/
theorem stratified_exists_lower {g : Gas} {s p ρ : ℝ → ℝ} {b : ℝ → Space} {γ gr H : ℝ} (hH : 0 < H) (hγ : 1 < γ)
    (hgr : 0 < gr) (hg : g.IsIdeal γ)
    (hP : ∀ L₀ > 0, ∀ L₁ > 0, (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium)
    (hb : ∀ z ∈ Icc 0 H, 0 < b z 0 ∧ b z 1 = 0 ∧ b z 2 = 0)
    (hG : ∃ a ∈ Icc 0 H, ∃ z ∈ Icc 0 H, p z + ‖b z‖ ^ 2 / 2 < movedPressure γ gr p ρ a z + ‖b a‖ ^ 2 / 2) :
    ∃ L > 0, ∀ L₀ ≥ L, ∀ L₁ > 0, ∃ X, (stratified g s p ρ b gr H L₀ L₁).region.IsAdmissible X ∧
      (stratified g s p ρ b gr H L₀ L₁).energy X < (stratified g s p ρ b gr H L₀ L₁).energy id := by
  obtain ⟨L, hL, h⟩ := stratified_not_lineStable hH hγ hgr hg hP hb hG
  refine ⟨L, hL, fun L₀ h₀ L₁ h₁ => ?_⟩
  have h₀' : 0 < L₀ := lt_of_lt_of_le hL h₀
  have hS : (stratified g s p ρ b gr H L₀ L₁).IsHorizontal L₀ L₁ H := by
    refine ⟨rfl, fun a ha => hb (a 2) ha, ?_, ?_, ?_⟩
    · intro a _ a' _ h2
      simp only [Plasma.totalPressure, stratified, h2]
    · intro a _ a' _ h2
      simp only [stratified, h2]
    · intro a _ a' _ h2
      simp only [stratified, h2]
  obtain ⟨Y, hY, hlow, -⟩ :=
    (straight_field_criterion h₀' h₁ hH (hP L₀ h₀' L₁ h₁) (Or.inr hS)).2 (h L₀ h₀ L₁ h₁) 1 one_pos
  exact ⟨Y 1, ⟨hY.isPlasmaMap 1 (by simp), Y, hY, fun _ _ => rfl⟩, hlow⟩

end PlasmaEnergy
