-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Curl
public import PlasmaEnergy.FieldFlow
public import PlasmaEnergy.RopeTwist

public section

/-!
# A vector potential in a cylinder, given by integrals along chords

For a point `p` inside the cylinder let `ℓ(p)` be the distance from `p` to the wall in the direction `-e₀`. If `b` is
divergence-free and tangent to the side wall, `b` is the curl of `c = (0, H₂, -H₁)` with
`H_i(p) = ∫_0^{ℓ(p)} b_i(p - t e₀) dt`.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {R L : ℝ}

/-- The points inside the cylinder. -/
@[expose] def innerCylinder (R L : ℝ) : Set Space := {p | p 0 ^ 2 + p 1 ^ 2 < R ^ 2 ∧ 0 < p 2 ∧ p 2 < L}

namespace ChordPotential

/-- The direction of the chords. -/
noncomputable abbrev e₀ : Space := EuclideanSpace.single 0 1

/-- The integral of a component of `B` over the segment from `p - s e₀` to `p`. -/
noncomputable def segment (B : Space → Space) (i : Fin 3) (z : Space × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z.2, B (z.1 - t • e₀) i

/-- The distance to the wall in the direction `-e₀`. -/
noncomputable def len (R : ℝ) (p : Space) : ℝ := p 0 + √(R ^ 2 - p 1 ^ 2)

variable {B : Space → Space}

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun a : Space => a i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff

theorem contDiff_integrand (hB : ContDiff ℝ ∞ B) (i : Fin 3) :
    ContDiff ℝ ∞ fun z : Space × ℝ => B (z.1 - z.2 • e₀) i :=
  (contDiff_coord i).comp (hB.comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const)))

theorem contDiff_segment (hB : ContDiff ℝ ∞ B) (i : Fin 3) : ContDiff ℝ ∞ (segment B i) :=
  ParameterIntegral.contDiff_primitive (contDiff_integrand hB i)

theorem hasDerivAt_component (hB : ContDiff ℝ ∞ B) (i : Fin 3) {c : ℝ → Space} {c' : Space} {t : ℝ}
    (hc : HasDerivAt c c' t) : HasDerivAt (fun t => B (c t) i) (fderiv ℝ B (c t) c' i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp (c t)
    ((hB.differentiable (by simp)) (c t)).hasFDerivAt).comp_hasDerivAt t hc

/-- The derivative under the integral, in one variable. -/
theorem hasDerivAt_param {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) {F' : ℝ → ℝ}
    (h : ∀ τ, HasDerivAt (fun t => F (t, τ)) (F' τ) 0) :
    HasDerivAt (fun t => ∫ τ in (0 : ℝ)..s, F (t, τ)) (∫ τ in (0 : ℝ)..s, F' τ) 0 := by
  have h1 := (ParameterIntegral.hasFDerivAt_integral hF 0 s (0 : ℝ)).hasDerivAt
  refine h1.congr_deriv ?_
  have hc : Continuous fun τ : ℝ => ParameterIntegral.partialDerivative F ((0 : ℝ), τ) :=
    (ParameterIntegral.contDiff_partialDerivative hF).continuous.comp (by fun_prop)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 s)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  exact (ParameterIntegral.partial_hasFDerivAt hF (0 : ℝ) τ).hasDerivAt.unique (h τ)

theorem fderiv_segment (hB : ContDiff ℝ ∞ B) (i : Fin 3) (p : Space) (s : ℝ) (v : Space) (σ : ℝ) :
    fderiv ℝ (segment B i) (p, s) (v, σ)
      = (∫ t in (0 : ℝ)..s, fderiv ℝ B (p - t • e₀) v i) + σ * B (p - s • e₀) i := by
  have hd := (contDiff_segment hB i).differentiable (by simp) (p, s)
  have hsplit : ((v, σ) : Space × ℝ) = (v, 0) + (0, σ) := by simp
  rw [hsplit, map_add]
  congr 1
  · refine RopeTwist.fderiv_line hd ?_
    have hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => B (p + z.1 • v - z.2 • e₀) i :=
      (contDiff_integrand hB i).comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
    have h := hasDerivAt_param hF s (F' := fun t => fderiv ℝ B (p - t • e₀) v i) fun t => by
      have h1 : HasDerivAt (fun τ : ℝ => p + τ • v - t • e₀) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).sub_const (t • e₀)
      have h2 := hasDerivAt_component hB i h1
      rwa [zero_smul, add_zero] at h2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
    simp [segment]
  · refine RopeTwist.fderiv_line hd ?_
    have hc : Continuous fun t : ℝ => B (p - t • e₀) i :=
      (contDiff_integrand hB i).continuous.comp (by fun_prop : Continuous fun t : ℝ => (p, t))
    have h1 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, B (p - t • e₀) i) (B (p - s • e₀) i) s :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have h2 : HasDerivAt (fun τ : ℝ => s + τ * σ) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add s
    have h3 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, B (p - t • e₀) i) (B (p - s • e₀) i) (s + 0 * σ) := by
      rwa [zero_mul, add_zero]
    refine ((h3.comp (0 : ℝ) h2).congr_deriv (mul_comm _ _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => ?_)
    simp [segment]

/-- The fundamental theorem along a chord. -/
theorem integral_fderiv_chord (hB : ContDiff ℝ ∞ B) (i : Fin 3) (p : Space) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, fderiv ℝ B (p - t • e₀) e₀ i = B p i - B (p - s • e₀) i := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -B (p - t • e₀) i) (fderiv ℝ B (p - t • e₀) e₀ i) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => p - t • e₀) (-e₀) t := by
      simpa using ((hasDerivAt_id t).smul_const e₀).const_sub p
    refine (hasDerivAt_component hB i h1).fun_neg.congr_deriv ?_
    rw [map_neg, PiLp.neg_apply, neg_neg]
  have hc : Continuous fun t : ℝ => fderiv ℝ B (p - t • e₀) e₀ i :=
    (contDiff_coord i).continuous.comp
      (((hB.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 s)]
  simp
  ring

/-! ### The length of the chord -/

theorem radicand_pos {p : Space} (hp : p ∈ innerCylinder R L) : 0 < R ^ 2 - p 1 ^ 2 := by
  have h1 : p 0 ^ 2 + p 1 ^ 2 < R ^ 2 := hp.1
  nlinarith [sq_nonneg (p 0)]

theorem abs_lt_sqrt {p : Space} (hp : p ∈ innerCylinder R L) : |p 0| < √(R ^ 2 - p 1 ^ 2) := by
  have h1 : p 0 ^ 2 + p 1 ^ 2 < R ^ 2 := hp.1
  exact (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)

theorem len_pos {p : Space} (hp : p ∈ innerCylinder R L) : 0 < len R p := by
  have h1 := (abs_lt.1 (abs_lt_sqrt hp)).1
  rw [len]; linarith

theorem len_le (hR : 0 < R) {p : Space} (hp : p ∈ innerCylinder R L) : len R p ≤ 2 * R := by
  have h1 := (abs_lt.1 (abs_lt_sqrt hp)).2
  have h2 : √(R ^ 2 - p 1 ^ 2) ≤ R := Real.sqrt_le_iff.2 ⟨hR.le, by nlinarith [sq_nonneg (p 1)]⟩
  rw [len]; linarith

theorem contDiffOn_len (R L : ℝ) : ContDiffOn ℝ 1 (len R) (innerCylinder R L) := fun p hp => by
  have h0 : ContDiffAt ℝ 1 (fun p : Space => p 0) p := ((contDiff_coord 0).of_le (by simp)).contDiffAt
  have h1 : ContDiffAt ℝ 1 (fun p : Space => p 1) p := ((contDiff_coord 1).of_le (by simp)).contDiffAt
  exact (h0.add ((contDiffAt_const.sub (h1.pow 2)).sqrt (radicand_pos hp).ne')).contDiffWithinAt

theorem fderiv_len {p : Space} (hp : p ∈ innerCylinder R L) (hd : DifferentiableAt ℝ (len R) p) (v : Space) :
    fderiv ℝ (len R) p v = v 0 - p 1 * v 1 / √(R ^ 2 - p 1 ^ 2) := by
  refine RopeTwist.fderiv_line hd ?_
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have h1 : HasDerivAt (fun t : ℝ => R ^ 2 - (p + t • v) 1 ^ 2) (-(2 * p 1 * v 1)) 0 :=
    (((hc 1).fun_pow 2).const_sub (R ^ 2)).congr_deriv (by simp)
  have h2 := (hc 0).fun_add (h1.sqrt (by rw [zero_smul, add_zero]; exact (radicand_pos hp).ne'))
  refine h2.congr_deriv ?_
  have h3 : √(R ^ 2 - p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (radicand_pos hp)).ne'
  rw [zero_smul, add_zero]
  field_simp
  ring

/-- The chord lies in the closed cylinder. -/
theorem chord_mem {p : Space} (hp : p ∈ innerCylinder R L) {t : ℝ} (ht : t ∈ Icc 0 (len R p)) :
    p - t • e₀ ∈ (cylinder R L).carrier := by
  have h1 := abs_lt.1 (abs_lt_sqrt hp)
  have h2 := Real.sq_sqrt (radicand_pos hp).le
  have ht2 : t ≤ p 0 + √(R ^ 2 - p 1 ^ 2) := ht.2
  have e0 : (p - t • e₀) 0 = p 0 - t := by simp
  have e1 : (p - t • e₀) 1 = p 1 := by simp
  have e2 : (p - t • e₀) 2 = p 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, e1]
    have h3 : (p 0 - t) ^ 2 ≤ √(R ^ 2 - p 1 ^ 2) ^ 2 := sq_le_sq' (by linarith) (by linarith [ht.1])
    linarith
  · rw [e2]; exact hp.2.1.le
  · rw [e2]; exact hp.2.2.le

/-! ### The potential -/

/-- The integral of a component of `B` over the chord. -/
noncomputable def chordIntegral (R : ℝ) (B : Space → Space) (i : Fin 3) (p : Space) : ℝ := segment B i (p, len R p)

/-- The vector potential `(0, H₂, -H₁)`. -/
noncomputable def potential (R : ℝ) (B : Space → Space) (p : Space) : Space :=
  !₂[0, chordIntegral R B 2 p, -chordIntegral R B 1 p]

theorem isOpen_innerCylinder (R L : ℝ) : IsOpen (innerCylinder R L) := by
  have h0 := (contDiff_coord 0).continuous
  have h1 := (contDiff_coord 1).continuous
  have h2 := (contDiff_coord 2).continuous
  exact (isOpen_lt ((h0.pow 2).add (h1.pow 2)) continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))

theorem contDiffOn_chordIntegral (hB : ContDiff ℝ ∞ B) (i : Fin 3) :
    ContDiffOn ℝ 1 (chordIntegral R B i) (innerCylinder R L) :=
  ((contDiff_segment hB i).of_le (by simp)).comp_contDiffOn (contDiffOn_id.prodMk (contDiffOn_len R L))

theorem contDiffOn_potential (hB : ContDiff ℝ ∞ B) : ContDiffOn ℝ 1 (potential R B) (innerCylinder R L) := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_chordIntegral hB 2
  · exact (contDiffOn_chordIntegral hB 1).neg

theorem fderiv_chordIntegral (hB : ContDiff ℝ ∞ B) (i : Fin 3) {p : Space} (hp : p ∈ innerCylinder R L) (v : Space) :
    fderiv ℝ (chordIntegral R B i) p v = (∫ t in (0 : ℝ)..len R p, fderiv ℝ B (p - t • e₀) v i)
      + (v 0 - p 1 * v 1 / √(R ^ 2 - p 1 ^ 2)) * B (p - len R p • e₀) i := by
  have hl : DifferentiableAt ℝ (len R) p :=
    ((contDiffOn_len R L).contDiffAt ((isOpen_innerCylinder R L).mem_nhds hp)).differentiableAt (by simp)
  have h1 := ((contDiff_segment hB i).differentiable (by simp) (p, len R p)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk hl.hasFDerivAt)
  have h2 : fderiv ℝ (chordIntegral R B i) p v = fderiv ℝ (segment B i) (p, len R p) (v, fderiv ℝ (len R) p v) :=
    congrArg (fun M : Space →L[ℝ] ℝ => M v) h1.fderiv
  rw [h2, fderiv_segment hB, fderiv_len hp hl]

/-- The curl of the potential is the field, if the field is divergence-free along the chord and tangent to the wall at the
end of the chord. -/
theorem curl_potential (hB : ContDiff ℝ ∞ B) {p : Space} (hp : p ∈ innerCylinder R L)
    (hdiv : ∀ t ∈ Icc 0 (len R p), LinearMap.trace ℝ Space (fderiv ℝ B (p - t • e₀)) = 0)
    (ht : -√(R ^ 2 - p 1 ^ 2) * B (p - len R p • e₀) 0 + p 1 * B (p - len R p • e₀) 1 = 0) :
    curl (potential R B) p = B p := by
  have hnhds := (isOpen_innerCylinder R L).mem_nhds hp
  have hd : DifferentiableAt ℝ (potential R B) p :=
    ((contDiffOn_potential hB).contDiffAt hnhds).differentiableAt (by simp)
  have hcomp : ∀ (i : Fin 3) (v : Space), fderiv ℝ (potential R B) p v i = fderiv ℝ (fun x => potential R B x i) p v :=
    fun i v => (congrArg (fun M : Space →L[ℝ] ℝ => M v)
      ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv).symm
  have h0 : ∀ v, fderiv ℝ (potential R B) p v 0 = 0 := fun v => by
    rw [hcomp]
    change fderiv ℝ (fun _ : Space => (0 : ℝ)) p v = 0
    simp
  have h1 : ∀ v, fderiv ℝ (potential R B) p v 1 = fderiv ℝ (chordIntegral R B 2) p v := fun v => hcomp 1 v
  have h2 : ∀ v, fderiv ℝ (potential R B) p v 2 = -fderiv ℝ (chordIntegral R B 1) p v := fun v => by
    rw [hcomp]
    change fderiv ℝ (fun x => -chordIntegral R B 1 x) p v = _
    rw [fderiv_fun_neg]
    rfl
  have hs : 0 < √(R ^ 2 - p 1 ^ 2) := Real.sqrt_pos.2 (radicand_pos hp)
  have hcont : ∀ (v : Space) (i : Fin 3), Continuous fun t : ℝ => fderiv ℝ B (p - t • e₀) v i := fun v i =>
    (contDiff_coord i).continuous.comp
      (((hB.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)
  have hx : ∀ i : Fin 3, fderiv ℝ (chordIntegral R B i) p e₀ = B p i := fun i => by
    rw [fderiv_chordIntegral hB i hp, integral_fderiv_chord hB]
    simp
  ext i
  fin_cases i
  · change fderiv ℝ (potential R B) p (EuclideanSpace.single 1 1) 2 - fderiv ℝ (potential R B) p (EuclideanSpace.single 2 1) 1
      = B p 0
    rw [h1, h2, fderiv_chordIntegral hB 1 hp, fderiv_chordIntegral hB 2 hp]
    -- the divergence along the chord
    have h3 : (∫ t in (0 : ℝ)..len R p, fderiv ℝ B (p - t • e₀) (EuclideanSpace.single 1 1) 1)
        + (∫ t in (0 : ℝ)..len R p, fderiv ℝ B (p - t • e₀) (EuclideanSpace.single 2 1) 2)
          = -(B p 0 - B (p - len R p • e₀) 0) := by
      rw [← integral_fderiv_chord hB 0 p (len R p), ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_add ((hcont _ _).intervalIntegrable _ _) ((hcont _ _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t htt => ?_
      rw [uIcc_of_le (len_pos hp).le] at htt
      have h4 := hdiv t htt
      rw [FieldFlow.trace_eq, Fin.sum_univ_three] at h4
      simp only
      linarith
    have h5 : p 1 * B (p - len R p • e₀) 1 = √(R ^ 2 - p 1 ^ 2) * B (p - len R p • e₀) 0 := by linarith
    have h6 : p 1 / √(R ^ 2 - p 1 ^ 2) * B (p - len R p • e₀) 1 = B (p - len R p • e₀) 0 := by
      rw [div_mul_eq_mul_div, h5]
      field_simp
    simp
    linarith
  · change fderiv ℝ (potential R B) p (EuclideanSpace.single 2 1) 0 - fderiv ℝ (potential R B) p (EuclideanSpace.single 0 1) 2
      = B p 1
    rw [h0, h2, hx 1]
    ring
  · change fderiv ℝ (potential R B) p (EuclideanSpace.single 0 1) 1 - fderiv ℝ (potential R B) p (EuclideanSpace.single 1 1) 0
      = B p 2
    rw [h0, h1, hx 2]
    ring

/-! ### The bounds -/

/-- The inequality of Cauchy and Schwarz on an interval. -/
theorem sq_integral_le {u : ℝ → ℝ} (hu : Continuous u) {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..s, u t) ^ 2 ≤ s * ∫ t in (0 : ℝ)..s, u t ^ 2 := by
  set I := ∫ t in (0 : ℝ)..s, u t with hI
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..s, (s * u t - I) ^ 2 :=
    intervalIntegral.integral_nonneg hs.le fun t _ => sq_nonneg _
  have h2 : ∫ t in (0 : ℝ)..s, (s * u t - I) ^ 2 = s ^ 2 * (∫ t in (0 : ℝ)..s, u t ^ 2) - 2 * s * I * I + I ^ 2 * s := by
    have h3 : ∀ t, (s * u t - I) ^ 2 = s ^ 2 * u t ^ 2 - 2 * s * I * u t + I ^ 2 := fun t => by ring
    simp only [h3]
    have c1 : Continuous fun t => s ^ 2 * u t ^ 2 := continuous_const.mul (hu.pow 2)
    have c2 : Continuous fun t => 2 * s * I * u t := continuous_const.mul hu
    have c3 : Continuous fun t => s ^ 2 * u t ^ 2 - 2 * s * I * u t := c1.sub c2
    rw [intervalIntegral.integral_add (c3.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
    ring
  rw [h2] at h1
  have h4 : 0 ≤ s * (s * (∫ t in (0 : ℝ)..s, u t ^ 2) - I ^ 2) := by nlinarith
  have h5 := nonneg_of_mul_nonneg_right h4 hs
  linarith

theorem sq_norm_potential_le (hB : ContDiff ℝ ∞ B) {p : Space} (hp : p ∈ innerCylinder R L) :
    ‖potential R B p‖ ^ 2 ≤ len R p * ∫ t in (0 : ℝ)..len R p, ‖B (p - t • e₀)‖ ^ 2 := by
  have hl := len_pos hp
  have hBc : Continuous fun t : ℝ => B (p - t • e₀) := hB.continuous.comp (by fun_prop)
  have hc : ∀ i : Fin 3, Continuous fun t : ℝ => B (p - t • e₀) i := fun i => (contDiff_coord i).continuous.comp hBc
  have h1 := sq_integral_le (hc 1) hl
  have h2 := sq_integral_le (hc 2) hl
  have h3 : ‖potential R B p‖ ^ 2 = (∫ t in (0 : ℝ)..len R p, B (p - t • e₀) 1) ^ 2
      + (∫ t in (0 : ℝ)..len R p, B (p - t • e₀) 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [potential, chordIntegral, segment, sq_abs]
    ring
  rw [h3]
  refine (add_le_add h1 h2).trans ?_
  have c1 : Continuous fun t : ℝ => B (p - t • e₀) 1 ^ 2 := (hc 1).pow 2
  have c2 : Continuous fun t : ℝ => B (p - t • e₀) 2 ^ 2 := (hc 2).pow 2
  have c3 : Continuous fun t : ℝ => ‖B (p - t • e₀)‖ ^ 2 := hBc.norm.pow 2
  rw [← mul_add, ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  refine intervalIntegral.integral_mono_on hl.le ((c1.add c2).intervalIntegrable _ _)
    (c3.intervalIntegrable _ _) fun t _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (B (p - t • e₀) 0)]

/-- The integral of the squares, by the invariance of the volume under translations. -/
theorem integral_sq_potential_le (hR : 0 < R) (hB : ContDiff ℝ ∞ B) (hc : IsCompact (cylinder R L).carrier) :
    ∫ p in innerCylinder R L, ‖potential R B p‖ ^ 2 ≤ (2 * R) ^ 2 * ∫ p in (cylinder R L).carrier, ‖B p‖ ^ 2 := by
  let g : Space → ℝ := (cylinder R L).carrier.indicator fun p => ‖B p‖ ^ 2
  have hDm : MeasurableSet (cylinder R L).carrier := hc.isClosed.measurableSet
  have hsq : Continuous fun p => ‖B p‖ ^ 2 := hB.continuous.norm.pow 2
  have hg0 : ∀ p, 0 ≤ g p := fun p => indicator_nonneg (fun _ _ => sq_nonneg _) p
  have hgin : ∀ p ∈ (cylinder R L).carrier, g p = ‖B p‖ ^ 2 := fun p hp => indicator_of_mem hp _
  have hgout : ∀ p ∉ (cylinder R L).carrier, g p = 0 := fun p hp => indicator_of_notMem hp _
  have hgm : Measurable g := hsq.measurable.indicator hDm
  have hgi : Integrable g := (integrable_indicator_iff hDm).2 (hsq.continuousOn.integrableOn_compact hc)
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * R))
  have hν : ν.real univ = 2 * R := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith), sub_zero]
  have htrans : ∀ t : ℝ, ∫ p, g (p - t • e₀) = ∫ p, g p := fun t => integral_sub_right_eq_self g (t • e₀)
  have hprod : Integrable (fun z : Space × ℝ => g (z.1 - z.2 • e₀)) (volume.prod ν) := by
    have hm : Measurable fun z : Space × ℝ => g (z.1 - z.2 • e₀) :=
      hgm.comp (measurable_fst.sub (measurable_snd.smul_const e₀))
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun t => hgi.comp_sub_right (t • e₀), ?_⟩
    have h1 : (fun t : ℝ => ∫ p, ‖g (p - t • e₀)‖) = fun _ => ∫ p, g p := by
      funext t
      rw [← htrans t]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => Real.norm_of_nonneg (hg0 _))
    rw [h1]
    exact integrable_const _
  have hI := hprod.integral_prod_left
  have hI0 : ∀ p, 0 ≤ ∫ t, g (p - t • e₀) ∂ν := fun p => integral_nonneg fun t => hg0 _
  -- the bound at a point
  have hpoint : ∀ p ∈ innerCylinder R L, ‖potential R B p‖ ^ 2 ≤ 2 * R * ∫ t, g (p - t • e₀) ∂ν := by
    intro p hp
    have hl := len_pos hp
    have hl2 := len_le hR hp
    refine (sq_norm_potential_le hB hp).trans ?_
    have h1 : ∫ t in (0 : ℝ)..len R p, ‖B (p - t • e₀)‖ ^ 2 = ∫ t in Ioc 0 (len R p), g (p - t • e₀) := by
      rw [intervalIntegral.integral_of_le hl.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      exact (hgin _ (chord_mem hp ⟨ht.1.le, ht.2⟩)).symm
    have h2 : IntegrableOn (fun t : ℝ => g (p - t • e₀)) (Ioc 0 (2 * R)) := by
      obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hsq.continuousOn
      have hm : Measurable fun t : ℝ => g (p - t • e₀) :=
        hgm.comp (measurable_const.sub (measurable_id.smul_const e₀))
      refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (max M 0)
        (Filter.Eventually.of_forall fun t => ?_)
      by_cases h : p - t • e₀ ∈ (cylinder R L).carrier
      · rw [hgin _ h]
        exact (hM _ h).trans (le_max_left _ _)
      · rw [hgout _ h, norm_zero]
        exact le_max_right _ _
    have h3 : ∫ t in Ioc 0 (len R p), g (p - t • e₀) ≤ ∫ t, g (p - t • e₀) ∂ν :=
      setIntegral_mono_set h2 (Filter.Eventually.of_forall fun t => hg0 _)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hl2))
    rw [h1]
    exact mul_le_mul hl2 h3 (integral_nonneg fun t => hg0 _) (by linarith)
  calc ∫ p in innerCylinder R L, ‖potential R B p‖ ^ 2
      ≤ ∫ p in innerCylinder R L, 2 * R * ∫ t, g (p - t • e₀) ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => sq_nonneg _)
          ((hI.const_mul (2 * R)).integrableOn) ?_
        exact (ae_restrict_iff' (isOpen_innerCylinder R L).measurableSet).2 (Filter.Eventually.of_forall hpoint)
    _ ≤ ∫ p, 2 * R * ∫ t, g (p - t • e₀) ∂ν :=
        setIntegral_le_integral (hI.const_mul (2 * R))
          (Filter.Eventually.of_forall fun p => mul_nonneg (by linarith) (hI0 p))
    _ = 2 * R * ∫ t, (∫ p, g (p - t • e₀)) ∂ν := by
        rw [integral_const_mul]
        congr 1
        exact integral_integral_swap (f := fun (p : Space) (t : ℝ) => g (p - t • e₀)) hprod
    _ = (2 * R) ^ 2 * ∫ p in (cylinder R L).carrier, ‖B p‖ ^ 2 := by
        simp only [htrans, integral_const, hν, smul_eq_mul]
        rw [show ∫ p, g p = _ from integral_indicator hDm]
        ring

end ChordPotential

open ChordPotential

/-- A divergence-free field in the cylinder that is tangent to the side wall is the curl of a field `c` inside the
cylinder, whose components are integrals over parts of the chords in the direction of the first axis. -/
theorem exists_chord_potential (hR : 0 < R) (hc : IsCompact (cylinder R L).carrier) {b : Space → Space}
    (hb : SmoothUpTo (cylinder R L).carrier b)
    (hdiv : ∀ p ∈ (cylinder R L).carrier, LinearMap.trace ℝ Space (fderiv ℝ b p) = 0)
    (ht : ∀ p ∈ (cylinder R L).carrier, p 0 ^ 2 + p 1 ^ 2 = R ^ 2 → p 0 * b p 0 + p 1 * b p 1 = 0) :
    ∃ c : Space → Space, ContDiffOn ℝ 1 c (innerCylinder R L) ∧ (∀ p ∈ innerCylinder R L, curl c p = b p) ∧
      (∃ M, ∀ p ∈ innerCylinder R L, ‖c p‖ ≤ M) ∧
      ∫ p in innerCylinder R L, ‖c p‖ ^ 2 ≤ (2 * R) ^ 2 * ∫ p in (cylinder R L).carrier, ‖b p‖ ^ 2 := by
  obtain ⟨B, O, hO, hDO, hBb, hB, -⟩ := FieldFlow.exists_cutoff hc hb
  have hD : ∀ p ∈ innerCylinder R L, p ∈ (cylinder R L).carrier := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hfd : ∀ p ∈ (cylinder R L).carrier, fderiv ℝ B p = fderiv ℝ b p := fun p hp =>
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [hO.mem_nhds (hDO hp)] with x hx using hBb x hx)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hB.continuous.continuousOn
  refine ⟨potential R B, contDiffOn_potential hB, fun p hp => ?_, ⟨2 * R * M, fun p hp => ?_⟩, ?_⟩
  · have hend := chord_mem hp (right_mem_Icc.2 (len_pos hp).le)
    have e0 : (p - len R p • e₀) 0 = -√(R ^ 2 - p 1 ^ 2) := by simp [len]
    have e1 : (p - len R p • e₀) 1 = p 1 := by simp
    rw [curl_potential hB hp (fun t htt => by rw [hfd _ (chord_mem hp htt)]; exact hdiv _ (chord_mem hp htt)) ?_,
      hBb p (hDO (hD p hp))]
    have h1 := ht _ hend (by rw [e0, e1, neg_sq, Real.sq_sqrt (radicand_pos hp).le]; ring)
    rw [e0, e1] at h1
    rw [hBb _ (hDO hend)]
    exact h1
  · have hl := len_pos hp
    have hl2 := len_le hR hp
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p (hD p hp))
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (sq_norm_potential_le hB hp).trans ?_
    have h1 : ∫ t in (0 : ℝ)..len R p, ‖B (p - t • e₀)‖ ^ 2 ≤ ∫ _t in (0 : ℝ)..len R p, M ^ 2 := by
      refine intervalIntegral.integral_mono_on hl.le ?_ (continuous_const.intervalIntegrable _ _) fun t htt => ?_
      · exact ((hB.continuous.comp (by fun_prop : Continuous fun t : ℝ => p - t • e₀)).norm.pow 2).intervalIntegrable _ _
      · exact pow_le_pow_left₀ (norm_nonneg _) (hM _ (chord_mem hp htt)) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    calc len R p * ∫ t in (0 : ℝ)..len R p, ‖B (p - t • e₀)‖ ^ 2 ≤ len R p * (len R p * M ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hl.le
      _ = len R p ^ 2 * M ^ 2 := by ring
      _ ≤ (2 * R) ^ 2 * M ^ 2 := by gcongr
      _ = (2 * R * M) ^ 2 := by ring
  · refine (integral_sq_potential_le hR hB hc).trans (le_of_eq ?_)
    congr 1
    exact setIntegral_congr_fun hc.isClosed.measurableSet fun p hp => by simp only [hBb p (hDO hp)]

end PlasmaEnergy
