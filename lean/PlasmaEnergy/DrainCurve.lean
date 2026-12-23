-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.DrainFunctions
public import PlasmaEnergy.Isothermal

public section

/-!
# The open loop of Proposition 7

All the mass of the line is assigned to the lower parts of two vertical legs, where it is in hydrostatic balance, and the
nearly empty upper parts rise to a great height.

The curve of the proof is a polygon. Each leg is divided into short pieces of equal height, and the label length and the
volume of a piece are the integrals of `p_c^(1/γ) (b/β)^(1/2)` and `(b/β)^(1/2)` over it. Because the energy is convex in
the velocity and in the change of volume, these means cost no more than the smooth leg, up to an error that tends to zero
with the length of the pieces. A small part of the labels is spread over the upper parts of the legs and the crossing.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace DrainCurve

/-! ## Labelled paths

Lengths are measured in scale heights and energies in units of the pressure on the original line, and heights are counted
from this line. A path is a function of the label `l`, the length on the original line. -/

/-- The energy per unit label of a curve at the point `x` with the velocity `v = dx/dl` and the change of volume `J`. -/
noncomputable def gain (γ b : ℝ) (x v : Space) (J : ℝ) : ℝ :=
  (J ^ (1 - γ) - 1) / (γ - 1) + (1 + b) * x 2 - (1 + 2 * b) + b * (‖v‖ ^ 2 / J) + (1 + b) * (Real.exp (-x 2) * J)

/-- The path `x` with the change of volume `J` leads from `A` to `B`, stays between the heights `lo` and `hi`, uses the
label length `ℓ`, and has at most the energy `E`. -/
structure IsPath (γ b lo hi ℓ E : ℝ) (A B : Space) (x : ℝ → Space) (J : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  continuous : Continuous x
  start : x 0 = A
  stop : x ℓ = B
  smooth_curve : PiecewiseSmooth ℓ x
  smooth_jacobian : PiecewiseSmooth ℓ J
  bounds : ∃ m > 0, ∃ M, ∀ t, m ≤ J t ∧ J t ≤ M
  height : ∀ t ∈ Icc 0 ℓ, x t 2 ∈ Icc lo hi
  integrable : IntervalIntegrable (fun l => gain γ b (x l) (deriv x l) (J l)) volume 0 ℓ
  energy : ∫ l in (0 : ℝ)..ℓ, gain γ b (x l) (deriv x l) (J l) ≤ E

/-- There is a path from `A` to `B` between the heights `lo` and `hi` with the label length `ℓ` and at most the energy
`E`. -/
def HasPath (γ b lo hi ℓ E : ℝ) (A B : Space) : Prop := ∃ x J, IsPath γ b lo hi ℓ E A B x J

variable {γ b lo hi ℓ ℓ₁ ℓ₂ E E₁ E₂ : ℝ} {A B C : Space}

theorem HasPath.mono (h : HasPath γ b lo hi ℓ E₁ A B) (hE : E₁ ≤ E₂) : HasPath γ b lo hi ℓ E₂ A B := by
  obtain ⟨x, J, h⟩ := h
  exact ⟨x, J, { h with energy := h.energy.trans hE }⟩

/-- The path that stays at one point and uses no labels. -/
theorem hasPath_refl (hA : A 2 ∈ Icc lo hi) : HasPath γ b lo hi 0 0 A A :=
  ⟨fun _ => A, fun _ => 1,
    { nonneg := le_rfl
      continuous := continuous_const
      start := rfl
      stop := rfl
      smooth_curve := LongLines.piecewiseSmooth_const _
      smooth_jacobian := LongLines.piecewiseSmooth_const _
      bounds := ⟨1, one_pos, 1, fun _ => ⟨le_rfl, le_rfl⟩⟩
      height := fun _ _ => hA
      integrable := IntervalIntegrable.refl
      energy := by simp }⟩

/-- Two piecewise smooth functions on consecutive intervals form a piecewise smooth function. -/
theorem piecewiseSmooth_glue {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : ℝ → F}
    (h₁ : PiecewiseSmooth ℓ₁ f₁) (h₂ : PiecewiseSmooth ℓ₂ f₂) :
    PiecewiseSmooth (ℓ₁ + ℓ₂) fun t => if t ≤ ℓ₁ then f₁ t else f₂ (t - ℓ₁) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t ℓ₁ with h | h
    · obtain ⟨g, hg, he⟩ := h₁.1 t ⟨ht.1, h⟩
      refine ⟨g, hg, ?_⟩
      filter_upwards [he, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr hr'
      rw [ite_eq_left (le_of_lt hr'), hr]
    · obtain ⟨g, hg, he⟩ := h₂.1 (t - ℓ₁) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨fun r => g (r - ℓ₁), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
      have hs : Tendsto (fun r => r - ℓ₁) (𝓝[>] t) (𝓝[>] (t - ℓ₁)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr using sub_lt_sub_right (mem_Ioi.1 hr) _
      filter_upwards [hs.eventually he, self_mem_nhdsWithin] with r hr hr'
      rw [ite_eq_right (not_le.2 (h.trans_lt hr')), hr]
  · rcases le_or_gt t ℓ₁ with h | h
    · obtain ⟨g, hg, he⟩ := h₁.2 t ⟨ht.1, h⟩
      refine ⟨g, hg, ?_⟩
      filter_upwards [he, self_mem_nhdsWithin] with r hr hr'
      rw [ite_eq_left ((le_of_lt hr').trans h), hr]
    · obtain ⟨g, hg, he⟩ := h₂.2 (t - ℓ₁) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨fun r => g (r - ℓ₁), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
      have hs : Tendsto (fun r => r - ℓ₁) (𝓝[<] t) (𝓝[<] (t - ℓ₁)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr using sub_lt_sub_right (mem_Iio.1 hr) _
      filter_upwards [hs.eventually he, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr hr'
      rw [ite_eq_right (not_le.2 hr'), hr]

/-- The integral does not depend on the values at the two ends. -/
theorem integral_congr_Ioo {f h : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hh : IntervalIntegrable h volume u v)
    (hf : ∀ t ∈ Ioo u v, f t = h t) :
    IntervalIntegrable f volume u v ∧ ∫ t in u..v, f t = ∫ t in u..v, h t := by
  have h2 : ∀ᵐ t ∂volume.restrict (uIoc u v), h t = f t := by
    rw [uIoc_of_le huv, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hf t ht).symm
  refine ⟨hh.congr_ae h2, ?_⟩
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
  rw [uIoc_of_le huv] at h2
  exact (integral_congr_ae h2).symm

/-- Two paths, one after the other. Label lengths and energies add up. -/
theorem HasPath.trans (h₁ : HasPath γ b lo hi ℓ₁ E₁ A B) (h₂ : HasPath γ b lo hi ℓ₂ E₂ B C) :
    HasPath γ b lo hi (ℓ₁ + ℓ₂) (E₁ + E₂) A C := by
  obtain ⟨x₁, J₁, h₁⟩ := h₁
  obtain ⟨x₂, J₂, h₂⟩ := h₂
  have hn₁ := h₁.nonneg
  have hn₂ := h₂.nonneg
  set x : ℝ → Space := fun t => if t ≤ ℓ₁ then x₁ t else x₂ (t - ℓ₁) with hx
  set J : ℝ → ℝ := fun t => if t ≤ ℓ₁ then J₁ t else J₂ (t - ℓ₁) with hJ
  have hx₁ : ∀ t ≤ ℓ₁, x t = x₁ t := fun t ht => ite_eq_left ht
  have hx₂ : ∀ t ≥ ℓ₁, x t = x₂ (t - ℓ₁) := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [hx₁ t h.ge, ← h, sub_self, h₁.stop, h₂.start]
    · exact ite_eq_right (not_le.2 h)
  have hJ₁ : ∀ t ≤ ℓ₁, J t = J₁ t := fun t ht => ite_eq_left ht
  have hJ₂ : ∀ t > ℓ₁, J t = J₂ (t - ℓ₁) := fun t ht => ite_eq_right (not_le.2 ht)
  have hi₂ : IntervalIntegrable (fun l => gain γ b (x₂ (l - ℓ₁)) (deriv x₂ (l - ℓ₁)) (J₂ (l - ℓ₁))) volume ℓ₁
      (ℓ₁ + ℓ₂) := by
    have h := h₂.integrable.comp_sub_right ℓ₁
    simpa [add_comm] using h
  obtain ⟨i₁, e₁⟩ := integral_congr_Ioo (f := fun l => gain γ b (x l) (deriv x l) (J l)) hn₁ h₁.integrable
    (fun t ht => by
      have hd : deriv x t = deriv x₁ t := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Iio_mem_nhds ht.2] with r hr using hx₁ r (le_of_lt hr)
      simp only [hx₁ t ht.2.le, hJ₁ t ht.2.le, hd])
  obtain ⟨i₂, e₂⟩ := integral_congr_Ioo (f := fun l => gain γ b (x l) (deriv x l) (J l))
    (by linarith : ℓ₁ ≤ ℓ₁ + ℓ₂) hi₂ (fun t ht => by
      have hd : deriv x t = deriv x₂ (t - ℓ₁) := by
        rw [← deriv_comp_sub_const]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Ioi_mem_nhds ht.1] with r hr using hx₂ r (le_of_lt hr)
      simp only [hx₂ t ht.1.le, hJ₂ t ht.1, hd])
  refine ⟨x, J, ⟨by linarith, ?_, by rw [hx₁ 0 hn₁, h₁.start], ?_, piecewiseSmooth_glue h₁.smooth_curve h₂.smooth_curve,
    piecewiseSmooth_glue h₁.smooth_jacobian h₂.smooth_jacobian, ?_, fun t ht => ?_, i₁.trans i₂, ?_⟩⟩
  · refine Continuous.if_le h₁.continuous (h₂.continuous.comp (continuous_id.sub continuous_const)) continuous_id
      continuous_const fun t ht => ?_
    simp only [ht, sub_self, h₁.stop, h₂.start]
  · rw [hx₂ _ (by linarith), add_sub_cancel_left, h₂.stop]
  · obtain ⟨m₁, hm₁, M₁, hb₁⟩ := h₁.bounds
    obtain ⟨m₂, hm₂, M₂, hb₂⟩ := h₂.bounds
    refine ⟨min m₁ m₂, lt_min hm₁ hm₂, max M₁ M₂, fun t => ?_⟩
    rcases le_or_gt t ℓ₁ with h | h
    · rw [hJ₁ t h]
      exact ⟨(min_le_left _ _).trans (hb₁ t).1, (hb₁ t).2.trans (le_max_left _ _)⟩
    · rw [hJ₂ t h]
      exact ⟨(min_le_right _ _).trans (hb₂ _).1, (hb₂ _).2.trans (le_max_right _ _)⟩
  · rcases le_total t ℓ₁ with h | h
    · rw [hx₁ t h]
      exact h₁.height t ⟨ht.1, h⟩
    · rw [hx₂ t h]
      exact h₂.height _ ⟨by linarith, by linarith [ht.2]⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, e₁, e₂]
    have h := intervalIntegral.integral_comp_sub_right (a := ℓ₁) (b := ℓ₁ + ℓ₂)
      (fun l => gain γ b (x₂ l) (deriv x₂ l) (J₂ l)) ℓ₁
    simp only [sub_self, add_sub_cancel_left] at h
    rw [h]
    exact add_le_add h₁.energy h₂.energy

/-! ## Straight pieces -/

theorem mul_rpow_div {γ M N : ℝ} (hM : 0 < M) (hN : 0 < N) : M * (N / M) ^ (1 - γ) = M ^ γ * N ^ (1 - γ) := by
  have h : M ^ γ = M / M ^ (1 - γ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hM _).ne', ← Real.rpow_add hM]
    norm_num
  rw [Real.div_rpow hN.le hM.le, h]
  ring

/-- A straight piece between the heights `u` and `v`, with constant velocity and constant change of volume. It uses the label
length `M` and fills the volume `N`. -/
theorem hasPath_straight {M N u v : ℝ} (hb : 0 < b) (hM : 0 < M) (hN : 0 < N) (hA : A 2 ∈ Icc u v)
    (hB : B 2 ∈ Icc u v) (hlo : lo ≤ u) (hhi : v ≤ hi) :
    HasPath γ b lo hi M ((M ^ γ * N ^ (1 - γ) - M) / (γ - 1) + (1 + b) * (v * M) - (1 + 2 * b) * M
      + b * (‖B - A‖ ^ 2 / N) + (1 + b) * (Real.exp (-u) * N)) A B := by
  set x : ℝ → Space := fun t => A + (t / M) • (B - A) with hx
  have hNM : 0 < N / M := div_pos hN hM
  have hd : ∀ t, deriv x t = M⁻¹ • (B - A) := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t / M) M⁻¹ t := by simpa using (hasDerivAt_id t).div_const M
    exact ((h1.smul_const (B - A)).const_add A).deriv
  have hcont : Continuous x := by
    rw [hx]
    fun_prop
  have hh : ∀ t, x t 2 = A 2 + t / M * (B 2 - A 2) := fun t => by simp [hx]
  have hmem : ∀ t ∈ Icc 0 M, x t 2 ∈ Icc u v := fun t ht => by
    have h1 : 0 ≤ t / M := div_nonneg ht.1 hM.le
    have h2 : t / M ≤ 1 := (div_le_one hM).2 ht.2
    rw [hh]
    constructor
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hB.1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hA.1)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hB.2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hA.2)]
  have hsmooth : ContDiff ℝ ∞ x :=
    contDiff_const.add ((contDiff_id.div_const M).smul contDiff_const)
  have hgain : ∀ t, gain γ b (x t) (deriv x t) (N / M) = ((N / M) ^ (1 - γ) - 1) / (γ - 1) + (1 + b) * x t 2
      - (1 + 2 * b) + b * (‖M⁻¹ • (B - A)‖ ^ 2 / (N / M)) + (1 + b) * (Real.exp (-x t 2) * (N / M)) := fun t => by
    rw [gain, hd]
  obtain ⟨i, e⟩ := LongLines.integral_piece_le (f := fun l => gain γ b (x l) (deriv x l) (N / M))
    (h := fun l => gain γ b (x l) (deriv x l) (N / M)) (C := ((N / M) ^ (1 - γ) - 1) / (γ - 1) + (1 + b) * v
      - (1 + 2 * b) + b * (‖M⁻¹ • (B - A)‖ ^ 2 / (N / M)) + (1 + b) * (Real.exp (-u) * (N / M))) hM.le
    (by
      simp only [hgain]
      have h2 : Continuous fun t => x t 2 := by fun_prop
      exact Continuous.continuousOn (by fun_prop))
    (fun _ _ => rfl)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hmem t ht
      rw [hgain]
      have h3 : Real.exp (-x t 2) * (N / M) ≤ Real.exp (-u) * (N / M) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hNM.le
      have hb1 : 0 < 1 + b := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hb1.le
      have h5 := mul_le_mul_of_nonneg_left h2 hb1.le
      linarith)
  refine ⟨x, fun _ => N / M, ⟨hM.le, hcont, by simp [hx], by simp [hx, hM.ne'], ?_, LongLines.piecewiseSmooth_const _,
    ⟨N / M, hNM, N / M, fun _ => ⟨le_rfl, le_rfl⟩⟩,
    fun t ht => ⟨hlo.trans (hmem t ht).1, (hmem t ht).2.trans hhi⟩, i, e.trans (le_of_eq ?_)⟩⟩
  · exact ⟨fun _ _ => ⟨x, hsmooth, Filter.Eventually.of_forall fun _ => rfl⟩,
      fun _ _ => ⟨x, hsmooth, Filter.Eventually.of_forall fun _ => rfl⟩⟩
  · rw [← mul_rpow_div hM hN, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM)]
    field_simp
    ring

/-! ## Vertical legs

A leg is described by functions of the height `Z`: the label length `m` and the volume `n` for each unit of height. A
polygon with constant velocity and constant change of volume on each piece has at most the energy of the leg, up to an
error that tends to zero with the length `η` of the pieces, because the energy is convex. -/

/-- The point at the horizontal coordinate `x` and the height `z`. -/
noncomputable def pt (x z : ℝ) : Space := !₂[x, 0, z]

theorem pt_height (x z : ℝ) : pt x z 2 = z := by simp [pt]

theorem norm_pt_sub_vertical (x z z' : ℝ) : ‖pt x z' - pt x z‖ ^ 2 = (z' - z) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, pt]

theorem norm_pt_sub_horizontal (x x' z : ℝ) : ‖pt x' z - pt x z‖ ^ 2 = (x' - x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, pt]

/-- The functions `m` and `n` describe a leg between the heights `u` and `v` with finite energy. -/
structure IsProfile (γ u v : ℝ) (m n : ℝ → ℝ) : Prop where
  pos_label : ∀ Z ∈ Ioo u v, 0 < m Z
  pos_volume : ∀ Z ∈ Ioo u v, 0 < n Z
  label : IntervalIntegrable m volume u v
  content : IntervalIntegrable n volume u v
  internal : IntervalIntegrable (fun Z => m Z ^ γ * n Z ^ (1 - γ)) volume u v
  inverse : IntervalIntegrable (fun Z => (n Z)⁻¹) volume u v

/-- The energy of a leg for each unit of height, with heights replaced by their upper bounds in an interval of the length
`η`. -/
noncomputable def dens (γ b η : ℝ) (m n : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (m Z ^ γ * n Z ^ (1 - γ) - m Z) / (γ - 1) + (1 + b) * ((Z + η) * m Z) - (1 + 2 * b) * m Z + b * (n Z)⁻¹
    + (1 + b) * (Real.exp (-Z + η) * n Z)

theorem IsProfile.mono {u v u' v' : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (h₁ : u ≤ u') (h₂ : u' ≤ v')
    (h₃ : v' ≤ v) : IsProfile γ u' v' m n := by
  have hs : Ioo u' v' ⊆ Ioo u v := Ioo_subset_Ioo h₁ h₃
  have hs' : uIcc u' v' ⊆ uIcc u v := by
    rw [uIcc_of_le h₂, uIcc_of_le (h₁.trans (h₂.trans h₃))]
    exact Icc_subset_Icc h₁ h₃
  exact ⟨fun Z hZ => h.pos_label Z (hs hZ), fun Z hZ => h.pos_volume Z (hs hZ), h.label.mono_set hs',
    h.content.mono_set hs', h.internal.mono_set hs', h.inverse.mono_set hs'⟩

theorem IsProfile.height_mul {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (η : ℝ) :
    IntervalIntegrable (fun Z => (Z + η) * m Z) volume u v :=
  h.label.continuousOn_mul (by fun_prop)

theorem IsProfile.exp_mul {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (η : ℝ) :
    IntervalIntegrable (fun Z => Real.exp (-Z + η) * n Z) volume u v :=
  h.content.continuousOn_mul (by fun_prop)

theorem IsProfile.integrable_dens {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (η : ℝ) :
    IntervalIntegrable (dens γ b η m n) volume u v :=
  (((((h.internal.sub h.label).div_const _).add ((h.height_mul η).const_mul _)).sub (h.label.const_mul _)).add
    (h.inverse.const_mul _)).add ((h.exp_mul η).const_mul _)

theorem IsProfile.integral_dens {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (η : ℝ) :
    ∫ Z in u..v, dens γ b η m n Z = ((∫ Z in u..v, m Z ^ γ * n Z ^ (1 - γ)) - ∫ Z in u..v, m Z) / (γ - 1)
      + (1 + b) * (∫ Z in u..v, (Z + η) * m Z) - (1 + 2 * b) * (∫ Z in u..v, m Z) + b * (∫ Z in u..v, (n Z)⁻¹)
      + (1 + b) * ∫ Z in u..v, Real.exp (-Z + η) * n Z := by
  have i1 := (h.internal.sub h.label).div_const (γ - 1)
  have i2 := (h.height_mul η).const_mul (1 + b)
  have i3 := h.label.const_mul (1 + 2 * b)
  have i4 := h.inverse.const_mul b
  have i5 := (h.exp_mul η).const_mul (1 + b)
  unfold dens
  rw [intervalIntegral.integral_add (((i1.add i2).sub i3).add i4) i5, intervalIntegral.integral_add ((i1.add i2).sub i3) i4,
    intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_div,
    intervalIntegral.integral_sub h.internal h.label, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The tangent of the convex function `m ^ γ n ^ (1 - γ)` at the ratio `q = m/n`. -/
theorem tangent_le {m n q : ℝ} (hγ : 1 < γ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) :
    γ * q ^ (γ - 1) * m - (γ - 1) * q ^ γ * n ≤ m ^ γ * n ^ (1 - γ) := by
  have h1 := one_add_mul_self_le_rpow_one_add (s := m / (n * q) - 1) (by
    have : 0 < m / (n * q) := by positivity
    linarith) hγ.le
  rw [add_sub_cancel, Real.div_rpow hm.le (by positivity), Real.mul_rpow hn.le hq.le] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hn (Real.rpow_pos_of_pos hq γ)).le
  have h3 : q ^ γ = q ^ (γ - 1) * q := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  have h4 : n * q ^ γ * (m ^ γ / (n ^ γ * q ^ γ)) = m ^ γ * n ^ (1 - γ) := by
    rw [Real.rpow_sub hn, Real.rpow_one]
    have := (Real.rpow_pos_of_pos hq γ).ne'
    have := (Real.rpow_pos_of_pos hn γ).ne'
    field_simp
  have h5 : n * q ^ γ * (1 + γ * (m / (n * q) - 1)) = γ * q ^ (γ - 1) * m - (γ - 1) * q ^ γ * n := by
    rw [h3]
    field_simp
    ring
  linarith

/-- The means of `m` and `n` do not have more internal energy than `m` and `n`. -/
theorem IsProfile.internal_le {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (hγ : 1 < γ) (huv : u ≤ v)
    (hM : 0 < ∫ Z in u..v, m Z) (hN : 0 < ∫ Z in u..v, n Z) :
    (∫ Z in u..v, m Z) ^ γ * (∫ Z in u..v, n Z) ^ (1 - γ) ≤ ∫ Z in u..v, m Z ^ γ * n Z ^ (1 - γ) := by
  set M := ∫ Z in u..v, m Z with hMdef
  set N := ∫ Z in u..v, n Z with hNdef
  have hq : 0 < M / N := div_pos hM hN
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo huv
    ((h.label.const_mul (γ * (M / N) ^ (γ - 1))).sub (h.content.const_mul ((γ - 1) * (M / N) ^ γ))) h.internal
    fun Z hZ => tangent_le hγ (h.pos_label Z hZ) (h.pos_volume Z hZ) hq
  rw [intervalIntegral.integral_sub (h.label.const_mul _) (h.content.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hMdef, ← hNdef] at h1
  refine le_trans (le_of_eq ?_) h1
  have h3 : (M / N) ^ γ = (M / N) ^ (γ - 1) * (M / N) := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  have h4 : M ^ γ * N ^ (1 - γ) = (M / N) ^ γ * N := by
    rw [Real.div_rpow hM.le hN.le, Real.rpow_sub hN, Real.rpow_one]
    ring
  rw [h4, h3]
  field_simp
  ring

/-- The inequality of Cauchy and Schwarz for `n` and `1/n`. -/
theorem IsProfile.inverse_le {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (huv : u ≤ v)
    (hN : 0 < ∫ Z in u..v, n Z) : (v - u) ^ 2 / (∫ Z in u..v, n Z) ≤ ∫ Z in u..v, (n Z)⁻¹ := by
  set N := ∫ Z in u..v, n Z with hNdef
  set a := (v - u) / N with ha
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo huv
    ((intervalIntegrable_const (c := 2 * a)).sub (h.content.const_mul (a ^ 2))) h.inverse fun Z hZ => by
      have hn := h.pos_volume Z hZ
      have h2 : (n Z)⁻¹ - (2 * a - a ^ 2 * n Z) = (1 - a * n Z) ^ 2 * (n Z)⁻¹ := by
        field_simp
        ring
      have h3 : 0 ≤ (1 - a * n Z) ^ 2 * (n Z)⁻¹ := by positivity
      linarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h.content.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, ← hNdef] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [ha, smul_eq_mul]
  field_simp
  ring

/-- One vertical piece, upwards and downwards. -/
theorem hasPath_step {u v η x : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (hγ : 1 < γ) (hb : 0 < b) (huv : u < v)
    (hη : v - u ≤ η) (hlo : lo ≤ u) (hhi : v ≤ hi) :
    HasPath γ b lo hi (∫ Z in u..v, m Z) (∫ Z in u..v, dens γ b η m n Z) (pt x u) (pt x v) ∧
      HasPath γ b lo hi (∫ Z in u..v, m Z) (∫ Z in u..v, dens γ b η m n Z) (pt x v) (pt x u) := by
  have hM : 0 < ∫ Z in u..v, m Z := intervalIntegral.intervalIntegral_pos_of_pos_on h.label h.pos_label huv
  have hN : 0 < ∫ Z in u..v, n Z := intervalIntegral.intervalIntegral_pos_of_pos_on h.content h.pos_volume huv
  have e1 := h.internal_le hγ huv.le hM hN
  have e2 := h.inverse_le huv.le hN
  have e3 : v * (∫ Z in u..v, m Z) ≤ ∫ Z in u..v, (Z + η) * m Z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo huv.le (h.label.const_mul _) (h.height_mul η) fun Z hZ =>
      mul_le_mul_of_nonneg_right (by linarith [hZ.1]) (h.pos_label Z hZ).le
  have e4 : Real.exp (-u) * (∫ Z in u..v, n Z) ≤ ∫ Z in u..v, Real.exp (-Z + η) * n Z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo huv.le (h.content.const_mul _) (h.exp_mul η) fun Z hZ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hZ.2])) (h.pos_volume Z hZ).le
  have key : ((∫ Z in u..v, m Z) ^ γ * (∫ Z in u..v, n Z) ^ (1 - γ) - ∫ Z in u..v, m Z) / (γ - 1)
      + (1 + b) * (v * ∫ Z in u..v, m Z) - (1 + 2 * b) * (∫ Z in u..v, m Z)
      + b * ((v - u) ^ 2 / ∫ Z in u..v, n Z) + (1 + b) * (Real.exp (-u) * ∫ Z in u..v, n Z) ≤
      ∫ Z in u..v, dens γ b η m n Z := by
    rw [h.integral_dens]
    have hb1 : 0 ≤ 1 + b := by linarith
    have f1 := div_le_div_of_nonneg_right (sub_le_sub_right e1 (∫ Z in u..v, m Z)) (sub_pos.2 hγ).le
    have f2 := mul_le_mul_of_nonneg_left e2 hb.le
    have f3 := mul_le_mul_of_nonneg_left e3 hb1
    have f4 := mul_le_mul_of_nonneg_left e4 hb1
    linarith
  have hu : pt x u 2 ∈ Icc u v := by rw [pt_height]; exact ⟨le_rfl, huv.le⟩
  have hv : pt x v 2 ∈ Icc u v := by rw [pt_height]; exact ⟨huv.le, le_rfl⟩
  constructor
  · have h1 := hasPath_straight (γ := γ) hb hM hN hu hv hlo hhi
    rw [norm_pt_sub_vertical] at h1
    exact h1.mono key
  · have h1 := hasPath_straight (γ := γ) hb hM hN hv hu hlo hhi
    rw [norm_pt_sub_vertical, ← neg_sub v u, neg_sq] at h1
    exact h1.mono key

/-- A polygon of `k` pieces for a vertical leg, upwards and downwards. -/
theorem hasPath_leg {u v x : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) (hγ : 1 < γ) (hb : 0 < b) (huv : u < v)
    {k : ℕ} (hk : 0 < k) :
    HasPath γ b u v (∫ Z in u..v, m Z) (∫ Z in u..v, dens γ b ((v - u) / k) m n Z) (pt x u) (pt x v) ∧
      HasPath γ b u v (∫ Z in u..v, m Z) (∫ Z in u..v, dens γ b ((v - u) / k) m n Z) (pt x v) (pt x u) := by
  set η : ℝ := (v - u) / k with hη
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hη0 : 0 < η := div_pos (by linarith) hk'
  have hend : u + k * η = v := by
    rw [hη]
    field_simp
    ring
  have key : ∀ i : ℕ, i ≤ k →
      HasPath γ b u v (∫ Z in u..(u + i * η), m Z) (∫ Z in u..(u + i * η), dens γ b η m n Z) (pt x u) (pt x (u + i * η)) ∧
      HasPath γ b u v (∫ Z in u..(u + i * η), m Z) (∫ Z in u..(u + i * η), dens γ b η m n Z) (pt x (u + i * η))
        (pt x u) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 : HasPath γ b u v 0 0 (pt x u) (pt x u) := hasPath_refl (by rw [pt_height]; exact ⟨le_rfl, huv.le⟩)
      simpa using h1
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have a1 : u ≤ u + i * η := by have : (0 : ℝ) ≤ i * η := by positivity
                                    linarith
      have a2 : u + i * η < u + (i + 1 : ℕ) * η := by push_cast; nlinarith
      have a3 : u + (i + 1 : ℕ) * η ≤ v := by
        have h3 : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
        have h4 := mul_le_mul_of_nonneg_right h3 hη0.le
        linarith
      have p1 := h.mono le_rfl a1 (a2.le.trans a3)
      have p2 := h.mono a1 a2.le a3
      obtain ⟨h3, h4⟩ := hasPath_step (x := x) (b := b) (η := η) p2 hγ hb a2 (by push_cast; linarith) a1 a3
      rw [← intervalIntegral.integral_add_adjacent_intervals p1.label p2.label,
        ← intervalIntegral.integral_add_adjacent_intervals (p1.integrable_dens η) (p2.integrable_dens η)]
      refine ⟨h1.trans h3, ?_⟩
      have h5 := h4.trans h2
      rwa [add_comm (∫ Z in u..(u + i * η), m Z), add_comm (∫ Z in u..(u + i * η), dens γ b η m n Z)]
  have h1 := key k le_rfl
  rwa [hend] at h1

/-! ## A path of negative energy is an admitted curve of the layer -/

theorem piecewiseSmooth_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {B L : ℝ} (hB : 0 < B)
    (h : PiecewiseSmooth L f) : PiecewiseSmooth (L / B) fun t => f (B * t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨g, hg, he⟩ := h.1 (B * t) ⟨mul_nonneg hB.le ht.1, by rw [mul_comm]; exact (lt_div_iff₀ hB).1 ht.2⟩
    refine ⟨fun r => g (B * r), hg.comp (contDiff_const.mul contDiff_id), ?_⟩
    have hs : Tendsto (fun r => B * r) (𝓝[>] t) (𝓝[>] (B * t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_lt_mul_of_pos_left (mem_Ioi.1 hr) hB
    filter_upwards [hs.eventually he] with r hr using hr
  · obtain ⟨g, hg, he⟩ := h.2 (B * t) ⟨mul_pos hB ht.1, by rw [mul_comm]; exact (le_div_iff₀ hB).1 ht.2⟩
    refine ⟨fun r => g (B * r), hg.comp (contDiff_const.mul contDiff_id), ?_⟩
    have hs : Tendsto (fun r => B * r) (𝓝[<] t) (𝓝[<] (B * t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_lt_mul_of_pos_left (mem_Iio.1 hr) hB
    filter_upwards [hs.eventually he] with r hr using hr

/-- The line at the height `z`, where the field has the strength `B`. -/
noncomputable def line (B z t : ℝ) : Space := pt 0 z + t • !₂[B, 0, 0]

theorem line_height (B z t : ℝ) : line B z t 2 = z := by simp [line, pt]

theorem line_sub (B z t : ℝ) : line B z t - line B z 0 = !₂[t * B, 0, 0] := by
  ext i
  fin_cases i <;> simp [line]

theorem continuous_line (B z : ℝ) : Continuous (line B z) := by
  unfold line
  fun_prop

/-- The line closes after one period. -/
theorem isLine_line {g : Gas} {s p ρ : ℝ → ℝ} {f : ℝ → Space} {gr H L₀ L₁ B z : ℝ} (h₀ : 0 < L₀) (hB : 0 < B)
    (hz : z ∈ Icc 0 H) (hf : f z = !₂[B, 0, 0]) :
    (stratified g s p ρ f gr H L₀ L₁).IsLine (line B z) (L₀ / B) := by
  have hmem : ∀ t, line B z t ∈ (stratified g s p ρ f gr H L₀ L₁).region.carrier := fun t => by
    show 0 ≤ line B z t 2 ∧ line B z t 2 ≤ H
    rw [line_height]
    exact hz
  refine ⟨div_pos h₀ hB, fun t _ => hmem t, fun t _ => ?_, fun t _ => notMem_empty _,
    Or.inr ⟨notMem_empty _, ?_, fun t ht h => ?_⟩⟩
  · have h1 : (stratified g s p ρ f gr H L₀ L₁).field (line B z t) = !₂[B, 0, 0] := by
      show f (line B z t 2) = _
      rw [line_height, hf]
    have h2 : HasDerivAt (line B z) ((1 : ℝ) • !₂[B, 0, 0]) t := ((hasDerivAt_id t).smul_const _).const_add _
    rw [h1]
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  · rw [line_sub, div_mul_cancel₀ _ hB.ne']
    exact mem_layer_periods.2 ⟨1, 0, by simp⟩
  · rw [line_sub] at h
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

/-- The function `w` of the isothermal layer for a label at the height `z` is the pressure on the line times `gain`. -/
theorem w_isothermal {g : Gas} {s : ℝ → ℝ} {p₁ ρ₁ H L₀ L₁ z J : ℝ} {c y v : Space} (hγ : 1 < γ) (hb : 0 < b)
    (hp : 0 < p₁) (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hP : (isothermal g s b p₁ ρ₁ H L₀ L₁).IsEquilibrium)
    (hz : z ∈ Icc 0 H) (hc : c 2 = z) (hJ : 0 < J) :
    (isothermal g s b p₁ ρ₁ H L₀ L₁).w c (pt 0 z + y) ((√(2 * b * p₁) * Real.exp (-z / 2)) • v) J =
      p₁ * Real.exp (-z) * gain γ b y v J := by
  have h := LongLines.w_eq (p := fun z => p₁ * Real.exp (-z)) (ρ := fun z => ρ₁ * Real.exp (-z))
    (b := fun z => !₂[√(2 * b * p₁) * Real.exp (-z / 2), 0, 0]) (gr := (1 + b) * p₁ / ρ₁) hγ hg hP (c := c)
    (x := pt 0 z + y) (v := (√(2 * b * p₁) * Real.exp (-z / 2)) • v) (by rw [hc]; exact hz) hJ
  have hh : (pt 0 z + y) 2 = z + y 2 := by simp [pt]
  have hs : √(2 * b * p₁) ^ 2 = 2 * b * p₁ := Real.sq_sqrt (by positivity)
  have he : Real.exp (-z / 2) ^ 2 = Real.exp (-z) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hv : ‖(√(2 * b * p₁) * Real.exp (-z / 2)) • v‖ ^ 2 = 2 * b * p₁ * Real.exp (-z) * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hs, he]
  have hf : ∀ z, ‖(!₂[√(2 * b * p₁) * Real.exp (-z / 2), 0, 0] : Space)‖ ^ 2 = 2 * (b * (p₁ * Real.exp (-z))) :=
    fun z => by linarith [Isothermal.norm_field_sq hb hp z]
  have hx : Real.exp (-(z + y 2)) = Real.exp (-z) * Real.exp (-y 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h.trans ?_
  simp only [hc, hh, hv, hf, hx, gain]
  have hγ' : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  field_simp
  ring

/-- A path of negative energy whose ends differ by one period, in a layer that is high enough, is an admitted curve with
negative energy for the line at the height `z`. -/
theorem not_lineStable {g : Gas} {s : ℝ → ℝ} {p₁ ρ₁ H L₀ L₁ z : ℝ} (hγ : 1 < γ) (hb : 0 < b)
    (hp : 0 < p₁) (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hP : (isothermal g s b p₁ ρ₁ H L₀ L₁).IsEquilibrium)
    (h₀ : 0 < L₀) (hz : z ∈ Icc 0 H) (hlo : 0 ≤ z + lo) (hhi : z + hi ≤ H) (h : HasPath γ b lo hi L₀ E A B)
    (hAB : B - A = !₂[L₀, 0, 0]) (hE : E < 0) : ¬(isothermal g s b p₁ ρ₁ H L₀ L₁).LineStable := by
  obtain ⟨x, J, h⟩ := h
  intro hstable
  set F : ℝ := √(2 * b * p₁) * Real.exp (-z / 2) with hF
  have hF0 : 0 < F := mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  obtain ⟨m, hm, M, hJ⟩ := h.bounds
  have hline : (isothermal g s b p₁ ρ₁ H L₀ L₁).IsLine (line F z) (L₀ / F) := isLine_line h₀ hF0 hz rfl
  have hcont : Continuous fun t => pt 0 z + x (F * t) :=
    continuous_const.add (h.continuous.comp (continuous_const.mul continuous_id))
  have hend : pt 0 z + x (F * (L₀ / F)) - (pt 0 z + x (F * 0)) = line F z (L₀ / F) - line F z 0 := by
    rw [mul_div_cancel₀ _ hF0.ne', mul_zero, h.start, h.stop, line_sub, div_mul_cancel₀ _ hF0.ne', add_sub_add_left_eq_sub,
      hAB]
  have hcomp : (isothermal g s b p₁ ρ₁ H L₀ L₁).IsCompetitor (line F z) (L₀ / F) (fun t => pt 0 z + x (F * t))
      fun t => J (F * t) := by
    refine ⟨⟨fun r t => (1 - r) • line F z t + r • (pt 0 z + x (F * t)), ?_, fun r hr t ht => ?_, fun t _ => ?_,
      fun r _ => ⟨?_, fun h => absurd h (notMem_empty _)⟩⟩,
      LongLines.piecewiseSmooth_add (LongLines.piecewiseSmooth_const _) (piecewiseSmooth_scale hF0 h.smooth_curve),
      piecewiseSmooth_scale hF0 h.smooth_jacobian, m, hm, M, fun t _ => hJ _⟩
    · have h1 := continuous_line F z
      have h2 := h.continuous
      exact Continuous.continuousOn (by fun_prop)
    · have h1 : line F z t ∈ (layer L₀ L₁ H ∅).carrier := by
        show 0 ≤ line F z t 2 ∧ line F z t 2 ≤ H
        rw [line_height]
        exact hz
      have h2 : pt 0 z + x (F * t) ∈ (layer L₀ L₁ H ∅).carrier := by
        obtain ⟨h3, h4⟩ := h.height (F * t)
          ⟨mul_nonneg hF0.le ht.1, by rw [mul_comm]; exact (le_div_iff₀ hF0).1 ht.2⟩
        have h5 : (pt 0 z + x (F * t)) 2 = z + x (F * t) 2 := by simp [pt]
        show 0 ≤ (pt 0 z + x (F * t)) 2 ∧ (pt 0 z + x (F * t)) 2 ≤ H
        rw [h5]
        constructor <;> linarith
      exact convex_layer h1 h2 (sub_nonneg.2 hr.2) hr.1 (by ring)
    · constructor <;> simp
    · calc (1 - r) • line F z (L₀ / F) + r • (pt 0 z + x (F * (L₀ / F)))
            - ((1 - r) • line F z 0 + r • (pt 0 z + x (F * 0)))
          = (1 - r) • (line F z (L₀ / F) - line F z 0)
            + r • (pt 0 z + x (F * (L₀ / F)) - (pt 0 z + x (F * 0))) := by module
        _ = line F z (L₀ / F) - line F z 0 := by rw [hend]; module
  have henergy : (isothermal g s b p₁ ρ₁ H L₀ L₁).lineEnergy (line F z) (L₀ / F) (fun t => pt 0 z + x (F * t))
      (fun t => J (F * t)) = p₁ * Real.exp (-z) * (F⁻¹ * ∫ l in (0 : ℝ)..L₀, gain γ b (x l) (deriv x l) (J l)) := by
    have h1 : ∀ t, (isothermal g s b p₁ ρ₁ H L₀ L₁).w (line F z t) (pt 0 z + x (F * t))
        (deriv (fun t => pt 0 z + x (F * t)) t) (J (F * t)) =
          p₁ * Real.exp (-z) * gain γ b (x (F * t)) (deriv x (F * t)) (J (F * t)) := fun t => by
      have h2 : deriv (fun t => pt 0 z + x (F * t)) t = F • deriv x (F * t) := by
        rw [deriv_const_add]
        exact deriv_comp_mul_left F x t
      rw [h2]
      exact w_isothermal hγ hb hp hρ hg hP hz (line_height _ _ _) (hm.trans_le (hJ _).1)
    unfold Plasma.lineEnergy
    simp only [h1]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun l => gain γ b (x l) (deriv x l) (J l)) hF0.ne', mul_zero,
      mul_div_cancel₀ _ hF0.ne', smul_eq_mul]
  have h1 := hstable _ _ hline _ _ hcomp
  rw [henergy] at h1
  have h2 := h.energy.trans_lt hE
  have h3 : p₁ * Real.exp (-z) * (F⁻¹ * ∫ l in (0 : ℝ)..L₀, gain γ b (x l) (deriv x l) (J l)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hp (Real.exp_pos _)) (mul_neg_of_pos_of_neg (inv_pos.2 hF0) h2)
  linarith

/-! ## The legs of Proposition 7 -/

variable {c T : ℝ}

theorem continuous_pressure (hγ : 1 < γ) (b c : ℝ) : Continuous (drainPressure γ b c) := by
  have h : 0 ≤ γ / (γ - 1) := div_nonneg (by linarith) (by linarith)
  exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr h

theorem continuous_field (hγ : 1 < γ) (b c : ℝ) : Continuous (drainField γ b c) := by
  have h := continuous_pressure hγ b c
  unfold drainField
  fun_prop

theorem continuous_root (hγ : 1 < γ) (b c : ℝ) : Continuous fun Z => drainField γ b c Z ^ (1 / 2 : ℝ) :=
  Continuous.rpow_const (continuous_field hγ b c) fun _ => Or.inr (by norm_num)

theorem pressure_nonneg (γ b c Z : ℝ) : 0 ≤ drainPressure γ b c Z := Real.rpow_nonneg (le_max_left _ _) _

/-- The height where the pressure of the gas in the legs vanishes. -/
noncomputable def top (γ b c : ℝ) : ℝ := (1 + c) / ((γ - 1) / γ * (1 + b))

theorem pressure_pos (hγ : 1 < γ) (hb : 0 < b) {Z : ℝ} (hZ : Z < top γ b c) : 0 < drainPressure γ b c Z := by
  have h1 : 0 < (γ - 1) / γ * (1 + b) := mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
  have h2 : Z * ((γ - 1) / γ * (1 + b)) < 1 + c := (lt_div_iff₀ h1).1 hZ
  exact Real.rpow_pos_of_pos (lt_max_of_lt_right (by linarith)) _

theorem pressure_eq_zero (hγ : 1 < γ) (hb : 0 < b) {Z : ℝ} (hZ : top γ b c ≤ Z) : drainPressure γ b c Z = 0 := by
  have h1 : 0 < (γ - 1) / γ * (1 + b) := mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
  have h2 : 1 + c ≤ Z * ((γ - 1) / γ * (1 + b)) := (div_le_iff₀ h1).1 hZ
  rw [drainPressure, max_eq_left (by linarith), Real.zero_rpow (div_pos (by linarith) (by linarith)).ne']

/-- The volume of the legs for each unit of height, `(b/β)^(1/2)`. -/
noncomputable def vol (γ b c Z : ℝ) : ℝ := √b * drainField γ b c Z ^ (-(1 / 2) : ℝ)

/-- The label length of the legs for each unit of height, `p_c^(1/γ) (b/β)^(1/2)`. -/
noncomputable def lab (γ b c Z : ℝ) : ℝ := drainPressure γ b c Z ^ (1 / γ) * vol γ b c Z

theorem vol_pos (hb : 0 < b) {Z : ℝ} (hZ : 0 < drainField γ b c Z) : 0 < vol γ b c Z :=
  mul_pos (Real.sqrt_pos.2 hb) (Real.rpow_pos_of_pos hZ _)

theorem lab_nonneg (hb : 0 < b) {Z : ℝ} (hZ : 0 < drainField γ b c Z) : 0 ≤ lab γ b c Z :=
  mul_nonneg (Real.rpow_nonneg (pressure_nonneg _ _ _ _) _) (vol_pos hb hZ).le

theorem inv_vol {Z : ℝ} (hZ : 0 < drainField γ b c Z) :
    (vol γ b c Z)⁻¹ = (√b)⁻¹ * drainField γ b c Z ^ (1 / 2 : ℝ) := by
  rw [vol, mul_inv, Real.rpow_neg hZ.le, inv_inv]

/-- The balance of forces in the legs in integrated form: `p_c = p_c^(1/γ) (1 + c - κ (1 + b) Z)`. -/
theorem pressure_eq (hγ : 1 < γ) (b c Z : ℝ) : drainPressure γ b c Z =
    drainPressure γ b c Z ^ (1 / γ) * (1 + c - (γ - 1) / γ * (1 + b) * Z) := by
  have h1 : 0 < γ - 1 := by linarith
  have h2 : 0 < γ := by linarith
  unfold drainPressure
  rcases le_or_gt (1 + c - (γ - 1) / γ * (1 + b) * Z) 0 with h | h
  · rw [max_eq_left h, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
  · rw [max_eq_right h.le, ← Real.rpow_mul h.le, ← Real.rpow_add_one h.ne']
    congr 1
    field_simp
    ring

/-- The energy of the legs for each unit of height. -/
theorem dens_lab (hγ : 1 < γ) (hb : 0 < b) {Z : ℝ} (hZ : 0 < drainField γ b c Z) :
    dens γ b 0 (lab γ b c) (vol γ b c) Z =
      (c / ((γ - 1) / γ) - 2 * b) * lab γ b c Z + 2 * √b * drainField γ b c Z ^ (1 / 2 : ℝ) := by
  have h1 : 0 < γ - 1 := by linarith
  have h2 : 0 < γ := by linarith
  have hn := vol_pos (γ := γ) (c := c) hb hZ
  have hP := pressure_nonneg γ b c Z
  have e1 : lab γ b c Z ^ γ * vol γ b c Z ^ (1 - γ) = drainPressure γ b c Z * vol γ b c Z := by
    rw [lab, Real.mul_rpow (Real.rpow_nonneg hP _) hn.le, ← Real.rpow_mul hP, one_div_mul_cancel h2.ne', Real.rpow_one,
      mul_assoc, ← Real.rpow_add hn]
    norm_num
  have hs : √b * √b = b := Real.mul_self_sqrt hb.le
  have hs0 : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have e2 : b * (vol γ b c Z)⁻¹ = √b * drainField γ b c Z ^ (1 / 2 : ℝ) := by
    rw [inv_vol hZ]
    field_simp
    linear_combination (-1 : ℝ) * hs
  have e3 : drainField γ b c Z * vol γ b c Z = √b * drainField γ b c Z ^ (1 / 2 : ℝ) := by
    have h : drainField γ b c Z ^ (1 / 2 : ℝ) = drainField γ b c Z ^ (-(1 / 2) : ℝ) * drainField γ b c Z := by
      rw [← Real.rpow_add_one hZ.ne']
      norm_num
    rw [vol, h]
    ring
  have e4 : (1 + b) * Real.exp (-Z) = drainField γ b c Z + drainPressure γ b c Z := by
    unfold drainField
    ring
  have e5 : drainPressure γ b c Z * vol γ b c Z = lab γ b c Z * (1 + c - (γ - 1) / γ * (1 + b) * Z) := by
    conv_lhs => rw [pressure_eq hγ]
    rw [lab]
    ring
  have e6 : (1 + b) * (Real.exp (-Z + 0) * vol γ b c Z) =
      √b * drainField γ b c Z ^ (1 / 2 : ℝ) + lab γ b c Z * (1 + c - (γ - 1) / γ * (1 + b) * Z) := by
    rw [add_zero, ← mul_assoc, e4, add_mul, e3, e5]
  rw [dens, e1, e2, e5, e6]
  field_simp
  ring

/-- The energy of a leg is a convex function of the label length. -/
theorem dens_convex {n : ℝ → ℝ} {m₀ m₁ : ℝ → ℝ} {Z ε : ℝ} (hγ : 1 < γ) (hn : 0 < n Z) (h0 : 0 ≤ m₀ Z) (h1 : 0 ≤ m₁ Z)
    (hε : ε ∈ Icc 0 1) : dens γ b 0 (fun Z => (1 - ε) * m₀ Z + ε * m₁ Z) n Z ≤
      (1 - ε) * dens γ b 0 m₀ n Z + ε * dens γ b 0 m₁ n Z := by
  have h := (convexOn_rpow hγ.le).2 (mem_Ici.2 h0) (mem_Ici.2 h1) (sub_nonneg.2 hε.2) hε.1 (by ring)
  simp only [smul_eq_mul] at h
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le (1 - γ)))
    (sub_pos.2 hγ).le
  unfold dens
  rw [← sub_nonneg] at h2 ⊢
  refine h2.trans (le_of_eq ?_)
  ring

section Leg

variable (hγ : 1 < γ) (hb : 0 < b) (hc : drainThreshold γ b < c) (hT : top γ b c ≤ T)

include hγ hb hc

theorem foot_lt_top : drainFoot γ b c < top γ b c := (drainFoot_mem hγ hb hc).2

theorem field_pos {Z : ℝ} (hZ : drainFoot γ b c < Z) : 0 < drainField γ b c Z :=
  ((drain_functions hγ hb).1 c hc).2.1 Z hZ

include hT

theorem integrable_vol : IntervalIntegrable (vol γ b c) volume (drainFoot γ b c) T := by
  obtain ⟨-, -, h3, -⟩ := (drain_functions hγ hb).1 c hc
  have hft := foot_lt_top hγ hb hc
  set y : ℝ := (drainFoot γ b c + top γ b c) / 2 with hy
  have hy1 : drainFoot γ b c < y := by linarith
  have hy2 : y < top γ b c := by linarith
  have i1 : IntervalIntegrable (fun Z => drainPressure γ b c Z ^ (1 / γ) * drainField γ b c Z ^ (-(1 / 2) : ℝ)) volume
      (drainFoot γ b c) y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy1.le).2 (h3.mono_set Ioc_subset_Ioi_self)
  have i2 := i1.continuousOn_mul (g := fun Z => (drainPressure γ b c Z ^ (1 / γ))⁻¹) (by
    rw [uIcc_of_le hy1.le]
    refine ContinuousOn.inv₀ (ContinuousOn.rpow_const (continuous_pressure hγ b c).continuousOn fun Z hZ => ?_)
      fun Z hZ => ?_
    · exact Or.inl (pressure_pos hγ hb (hZ.2.trans_lt hy2)).ne'
    · exact (Real.rpow_pos_of_pos (pressure_pos hγ hb (hZ.2.trans_lt hy2)) _).ne')
  have i3 := (integral_congr_Ioo (f := fun Z => drainField γ b c Z ^ (-(1 / 2) : ℝ)) hy1.le i2 fun Z hZ => by
    have h := (Real.rpow_pos_of_pos (pressure_pos (c := c) hγ hb (hZ.2.trans hy2)) (1 / γ)).ne'
    field_simp).1
  have i4 : IntervalIntegrable (fun Z => drainField γ b c Z ^ (-(1 / 2) : ℝ)) volume y T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (hy2.le.trans hT)]
    exact ContinuousOn.rpow_const (continuous_field hγ b c).continuousOn fun Z hZ =>
      Or.inl (field_pos hγ hb hc (hy1.trans_le hZ.1)).ne'
  exact (i3.trans i4).const_mul √b

theorem integrable_lab : IntervalIntegrable (lab γ b c) volume (drainFoot γ b c) T :=
  (integrable_vol hγ hb hc hT).continuousOn_mul
    (Continuous.rpow_const (continuous_pressure hγ b c) fun _ => Or.inr (by positivity)).continuousOn

/-- Both legs up to the height `T` supply the whole length of the line. -/
theorem integral_lab : 2 * ∫ Z in (drainFoot γ b c)..T, lab γ b c Z = drainLength γ b c := by
  have hft := foot_lt_top hγ hb hc
  have h1 : ∫ Z in Ioi (drainFoot γ b c), drainPressure γ b c Z ^ (1 / γ) * drainField γ b c Z ^ (-(1 / 2) : ℝ) =
      ∫ Z in Ioc (drainFoot γ b c) T, drainPressure γ b c Z ^ (1 / γ) * drainField γ b c Z ^ (-(1 / 2) : ℝ) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun Z hZ => ?_
    have h2 : T < Z := by
      by_contra h
      exact hZ.2 ⟨hZ.1, not_lt.1 h⟩
    rw [pressure_eq_zero hγ hb (hT.trans h2.le), Real.zero_rpow (by positivity), zero_mul]
  rw [drainLength, h1, ← intervalIntegral.integral_of_le (hft.le.trans hT), mul_assoc,
    ← intervalIntegral.integral_const_mul (√b)]
  congr 1
  refine intervalIntegral.integral_congr fun Z _ => ?_
  simp only [lab, vol]
  ring

theorem integral_root_le : ∫ Z in (drainFoot γ b c)..T, drainField γ b c Z ^ (1 / 2 : ℝ) ≤
    ∫ Z in Ioi (drainFoot γ b c), drainField γ b c Z ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_of_le ((foot_lt_top hγ hb hc).le.trans hT)]
  refine setIntegral_mono_set ((drain_functions hγ hb).1 c hc).2.2.2 ?_ (Ioc_subset_Ioi_self.eventuallyLE)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z hZ
  exact Real.rpow_nonneg (field_pos hγ hb hc hZ).le _

/-- The two legs up to the height `T`, without the crossing, have at most the energy `F(c)`. -/
theorem integral_dens_lab : IntervalIntegrable (dens γ b 0 (lab γ b c) (vol γ b c)) volume (drainFoot γ b c) T ∧
    2 * ∫ Z in (drainFoot γ b c)..T, dens γ b 0 (lab γ b c) (vol γ b c) Z ≤ drainEnergy γ b c := by
  have i1 := (integrable_lab hγ hb hc hT).const_mul (c / ((γ - 1) / γ) - 2 * b)
  have i0 : IntervalIntegrable (fun Z => drainField γ b c Z ^ (1 / 2 : ℝ)) volume (drainFoot γ b c) T :=
    (continuous_root hγ b c).intervalIntegrable _ _
  have i2 := i0.const_mul (2 * √b)
  obtain ⟨i, e⟩ := integral_congr_Ioo (f := dens γ b 0 (lab γ b c) (vol γ b c)) ((foot_lt_top hγ hb hc).le.trans hT)
    (i1.add i2) fun Z hZ => dens_lab hγ hb (field_pos hγ hb hc hZ.1)
  refine ⟨i, ?_⟩
  rw [e]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    drainEnergy, ← integral_lab hγ hb hc hT]
  have h := mul_le_mul_of_nonneg_left (integral_root_le hγ hb hc hT) (by positivity : 0 ≤ 4 * √b)
  linarith

/-- A leg with a small additional label length `a` everywhere has a finite energy. -/
theorem isProfile {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    IsProfile γ (drainFoot γ b c) T (fun Z => r * lab γ b c Z + a) (vol γ b c) := by
  have hle := (foot_lt_top hγ hb hc).le.trans hT
  have i1 := integrable_vol hγ hb hc hT
  have h2 : 0 < γ := by linarith
  have hroot := continuous_root hγ b c
  have hpow : Continuous fun Z => drainPressure γ b c Z ^ (1 / γ) :=
    Continuous.rpow_const (continuous_pressure hγ b c) fun _ => Or.inr (by positivity)
  refine ⟨fun Z hZ => ?_, fun Z hZ => vol_pos hb (field_pos hγ hb hc hZ.1),
    ((integrable_lab hγ hb hc hT).const_mul r).add intervalIntegrable_const, i1, ?_, ?_⟩
  · have h := lab_nonneg hb (field_pos hγ hb hc hZ.1)
    positivity
  · have i2 := i1.continuousOn_mul (g := fun Z => (r * drainPressure γ b c Z ^ (1 / γ)
        + a * ((√b)⁻¹ * drainField γ b c Z ^ (1 / 2 : ℝ))) ^ γ)
      (Continuous.rpow_const (by fun_prop) fun _ => Or.inr h2.le).continuousOn
    refine (integral_congr_Ioo hle i2 fun Z hZ => ?_).1
    have hf := field_pos hγ hb hc hZ.1
    have hn := vol_pos hb hf
    have hP := Real.rpow_nonneg (pressure_nonneg γ b c Z) (1 / γ)
    rw [← inv_vol hf]
    have e1 : r * lab γ b c Z + a = (r * drainPressure γ b c Z ^ (1 / γ) + a * (vol γ b c Z)⁻¹) * vol γ b c Z := by
      rw [lab, add_mul, inv_mul_cancel_right₀ hn.ne']
      ring
    rw [e1, Real.mul_rpow (by positivity) hn.le, mul_assoc, ← Real.rpow_add hn]
    norm_num
  · exact (integral_congr_Ioo hle ((hroot.const_mul (√b)⁻¹).intervalIntegrable _ _) fun Z hZ =>
      inv_vol (field_pos hγ hb hc hZ.1)).1

end Leg

/-- The energy of a leg depends continuously on the length of the pieces. -/
theorem IsProfile.tendsto_dens {u v : ℝ} {m n : ℝ → ℝ} (h : IsProfile γ u v m n) :
    Tendsto (fun η => ∫ Z in u..v, dens γ b η m n Z) (𝓝 0) (𝓝 (∫ Z in u..v, dens γ b 0 m n Z)) := by
  have e1 : ∀ η, ∫ Z in u..v, (Z + η) * m Z = (∫ Z in u..v, (Z + 0) * m Z) + η * ∫ Z in u..v, m Z := fun η => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h.height_mul 0) (h.label.const_mul η)]
    refine intervalIntegral.integral_congr fun Z _ => ?_
    ring
  have e2 : ∀ η, ∫ Z in u..v, Real.exp (-Z + η) * n Z = Real.exp η * ∫ Z in u..v, Real.exp (-Z + 0) * n Z := fun η => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun Z _ => ?_
    simp only [Real.exp_add, Real.exp_zero]
    ring
  have hcont : Continuous fun η => ∫ Z in u..v, dens γ b η m n Z := by
    simp only [h.integral_dens]
    conv =>
      enter [1, η]
      rw [e1 η, e2 η]
    fun_prop
  exact hcont.tendsto 0

/-! ## The whole loop -/

theorem HasPath.congr_label (h : HasPath γ b lo hi ℓ₁ E A B) (e : ℓ₁ = ℓ₂) : HasPath γ b lo hi ℓ₂ E A B := e ▸ h

/-- If `F(c) < 0`, some path up to a great height, across, and down again has negative energy. It uses the label length
`𝓛(c)`, and its ends have the distance `𝓛(c)`. -/
theorem exists_path (hγ : 1 < γ) (hb : 0 < b) (hc : drainThreshold γ b < c) (h0 : drainEnergy γ b c < 0)
    (hL : 0 < drainLength γ b c) : ∃ T, ∃ E < 0, HasPath γ b (drainFoot γ b c) T (drainLength γ b c) E
      (pt 0 (drainFoot γ b c)) (pt (drainLength γ b c) (drainFoot γ b c)) := by
  have hft := foot_lt_top hγ hb hc
  set L := drainLength γ b c with hLdef
  set Z₁ := drainFoot γ b c with hZ₁
  have hγ0 : 0 < γ := by linarith
  -- the height of the crossing
  have hlim : Tendsto (fun T : ℝ => (b * L ^ 2 + (1 + b)) * Real.exp (-(T / 2))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).const_mul
      (b * L ^ 2 + (1 + b))
    simpa using h
  obtain ⟨T, hT1, hT⟩ := ((hlim.eventually (gt_mem_nhds (neg_pos.2 h0))).and (eventually_ge_atTop (top γ b c))).exists
  have hlt : Z₁ < T := hft.trans_le hT
  set N : ℝ := Real.exp (T / 2) with hN
  have hN0 : 0 < N := Real.exp_pos _
  have hcross : b * (L ^ 2 / N) + (1 + b) * (Real.exp (-T) * N) = (b * L ^ 2 + (1 + b)) * Real.exp (-(T / 2)) := by
    have e1 : L ^ 2 / N = L ^ 2 * Real.exp (-(T / 2)) := by rw [Real.exp_neg, div_eq_mul_inv]
    have e2 : Real.exp (-T) * N = Real.exp (-(T / 2)) := by
      rw [hN, ← Real.exp_add]
      congr 1
      ring
    rw [e1, e2]
    ring
  -- the additional label length of the legs
  set a : ℝ := L / (4 * (T - Z₁)) with ha
  have hTZ : 0 < T - Z₁ := by linarith
  have ha0 : 0 < a := by positivity
  have haT : a * (T - Z₁) = L / 4 := by
    rw [ha]
    field_simp
  obtain ⟨j₀, hD₀⟩ := integral_dens_lab hγ hb hc hT
  have hconst : IsProfile γ Z₁ T (fun _ => a) (vol γ b c) := by
    have h := isProfile hγ hb hc hT le_rfl ha0
    simpa using h
  set D₀ := ∫ Z in Z₁..T, dens γ b 0 (lab γ b c) (vol γ b c) Z with hD₀def
  set D₁ := ∫ Z in Z₁..T, dens γ b 0 (fun _ => a) (vol γ b c) Z with hD₁def
  -- the energy of the crossing
  set K : ℝ → ℝ := fun ε => ((ε * L / 2) ^ γ * N ^ (1 - γ) - ε * L / 2) / (γ - 1) + (1 + b) * (T * (ε * L / 2))
    - (1 + 2 * b) * (ε * L / 2) + b * (L ^ 2 / N) + (1 + b) * (Real.exp (-T) * N) with hK
  have hcont : Continuous fun ε => 2 * ((1 - ε) * D₀ + ε * D₁) + K ε := by
    have h1 : Continuous fun ε : ℝ => (ε * L / 2) ^ γ :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr hγ0.le
    rw [hK]
    fun_prop
  have hzero : 2 * ((1 - 0) * D₀ + 0 * D₁) + K 0 < 0 := by
    have h1 : K 0 = b * (L ^ 2 / N) + (1 + b) * (Real.exp (-T) * N) := by
      simp [hK, Real.zero_rpow hγ0.ne']
    rw [h1, hcross]
    linarith
  obtain ⟨ε, hε, hε0, hε1⟩ := (((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hzero)
    |>.and (Ioo_mem_nhdsGT one_pos)).exists
  -- the legs
  have hm := isProfile hγ hb hc hT (sub_nonneg.2 hε1.le) (mul_pos hε0 ha0)
  set m : ℝ → ℝ := fun Z => (1 - ε) * lab γ b c Z + ε * a with hmdef
  have hlab : ∫ Z in Z₁..T, m Z = (1 - ε) * (L / 2) + ε * (L / 4) := by
    have h1 := integral_lab hγ hb hc hT
    rw [hmdef, intervalIntegral.integral_add ((integrable_lab hγ hb hc hT).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [← hLdef, ← hZ₁] at h1
    linear_combination (1 - ε) / 2 * h1 + ε * haT
  have hdens : ∫ Z in Z₁..T, dens γ b 0 m (vol γ b c) Z ≤ (1 - ε) * D₀ + ε * D₁ := by
    have j₁ := hconst.integrable_dens (b := b) 0
    rw [hD₀def, hD₁def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (j₀.const_mul _) (j₁.const_mul _)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hlt.le (hm.integrable_dens 0)
      ((j₀.const_mul _).add (j₁.const_mul _)) fun Z hZ => ?_
    have hf := field_pos hγ hb hc hZ.1
    exact dens_convex hγ (vol_pos hb hf) (lab_nonneg hb hf) ha0.le ⟨hε0.le, hε1.le⟩
  -- the number of the pieces
  have hk := ((hm.tendsto_dens (b := b)).comp (tendsto_const_div_atTop_nhds_zero_nat (T - Z₁))).const_mul 2
    |>.add_const (K ε)
  obtain ⟨k, hk1, hk2⟩ := ((hk.eventually (gt_mem_nhds (by linarith :
    2 * (∫ Z in Z₁..T, dens γ b 0 m (vol γ b c) Z) + K ε < 0))).and (eventually_gt_atTop 0)).exists
  simp only [Function.comp] at hk1
  have hεL : 0 < ε * L / 2 := by positivity
  have p₁ := (hasPath_leg (x := 0) hm hγ hb hlt hk2).1
  have p₂ := hasPath_straight (γ := γ) (lo := Z₁) (hi := T) (A := pt 0 T) (B := pt L T) (u := T) (v := T) hb hεL hN0
    (by rw [pt_height]; exact ⟨le_rfl, le_rfl⟩) (by rw [pt_height]; exact ⟨le_rfl, le_rfl⟩) hlt.le le_rfl
  have p₃ := (hasPath_leg (x := L) hm hγ hb hlt hk2).2
  rw [norm_pt_sub_horizontal, sub_zero] at p₂
  refine ⟨T, _, ?_, (p₁.trans (p₂.trans p₃)).congr_label ?_⟩
  · refine lt_of_le_of_lt (le_of_eq ?_) hk1
    rw [hK]
    ring
  · rw [hlab]
    ring

end DrainCurve

/-- If `F(c) < 0` and the period of the field lines is `𝓛(c)`, a line of a sufficiently high layer of the isothermal
atmosphere has an admitted curve with negative energy. -/
theorem isothermal_not_lineStable {g : Gas} {s : ℝ → ℝ} {γ b p₁ ρ₁ c L₁ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (hp : 0 < p₁)
    (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hc : drainThreshold γ b < c) (h0 : drainEnergy γ b c < 0) (hL₁ : 0 < L₁)
    (hP : ∀ H > 0, (isothermal g s b p₁ ρ₁ H (drainLength γ b c) L₁).IsEquilibrium) :
    ∃ H > 0, ¬(isothermal g s b p₁ ρ₁ H (drainLength γ b c) L₁).LineStable := by
  -- the period is positive, because every point of the layer has a translate in the cell
  have hL : 0 < drainLength γ b c := by
    obtain ⟨p, ⟨-, hp'⟩, -⟩ := (hP 1 one_pos).region_regular.existsUnique_cell 0 (by
      show 0 ≤ (0 : Space) 2 ∧ (0 : Space) 2 ≤ 1
      simp)
    exact hp'.1.1.trans_lt hp'.1.2
  obtain ⟨T, E, hE, h⟩ := DrainCurve.exists_path hγ hb hc h0 hL
  -- the height of the line and of the layer
  set z : ℝ := max 0 (-drainFoot γ b c) with hz
  have hz0 : 0 ≤ z := le_max_left _ _
  have hz1 : -drainFoot γ b c ≤ z := le_max_right _ _
  have hT0 : 0 ≤ max 0 T := le_max_left _ _
  have hT1 : T ≤ max 0 T := le_max_right _ _
  have hH : 0 < z + max 0 T + 1 := by linarith
  refine ⟨z + max 0 T + 1, hH, DrainCurve.not_lineStable (z := z) hγ hb hp hρ hg (hP _ hH) hL ⟨hz0, by linarith⟩
    (by linarith) (by linarith) h ?_ hE⟩
  ext i
  fin_cases i <;> simp [DrainCurve.pt]

end PlasmaEnergy
