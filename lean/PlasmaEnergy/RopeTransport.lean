-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.RopeTwist
public import PlasmaEnergy.RopePotential
public import PlasmaEnergy.FieldDerivative
public import PlasmaEnergy.Rope

public section

/-!
# The term of second order in the energy of a thin rope

The label `ζ(a) = e^{-i q a₂} (a₀ + i a₁)` is constant on the lines of the field of Gold and Hoyle. Along a line, the label of
the transported point starts and ends at the label of the line. So the integral of `(B₀ - 2 q A₀) · b` over the plasma is an
integral over thin triangles in the plane of the labels, which is of second order in `b`.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {R L Bc q : ℝ}

namespace RopeTransport

open RopeTwist

/-! ### Smooth functions up to the walls -/

section Smooth

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set E}

theorem smoothUpTo_comp {g : F → G} {f : E → F} (hg : ContDiff ℝ ∞ g) (hf : SmoothUpTo D f) :
    SmoothUpTo D fun a => g (f a) := by
  obtain ⟨U, hU, hD, h⟩ := hf
  exact ⟨U, hU, hD, hg.comp_contDiffOn h⟩

theorem smoothUpTo_prodMk {f : E → F} {g : E → G} (hf : SmoothUpTo D f) (hg : SmoothUpTo D g) :
    SmoothUpTo D fun a => (f a, g a) := by
  obtain ⟨U, hU, hD, h⟩ := hf
  obtain ⟨V, hV, hD', h'⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hD hD', (h.mono inter_subset_left).prodMk (h'.mono inter_subset_right)⟩

end Smooth

/-! ### The label -/

/-- The label `e^{-i q a₂} (a₀ + i a₁)` of a point. -/
@[expose] noncomputable def label (q : ℝ) (a : Space) : ℂ :=
  ((Real.cos (q * a 2) * a 0 + Real.sin (q * a 2) * a 1 : ℝ) : ℂ)
    + ((Real.cos (q * a 2) * a 1 - Real.sin (q * a 2) * a 0 : ℝ) : ℂ) * Complex.I

/-- The derivative of the label at `x` in the direction `w`. -/
@[expose] noncomputable def labelDeriv (q : ℝ) (x w : Space) : ℂ :=
  ((Real.cos (q * x 2) * (w 0 + q * w 2 * x 1) + Real.sin (q * x 2) * (w 1 - q * w 2 * x 0) : ℝ) : ℂ)
    + ((Real.cos (q * x 2) * (w 1 - q * w 2 * x 0) - Real.sin (q * x 2) * (w 0 + q * w 2 * x 1) : ℝ) : ℂ) * Complex.I

theorem label_re (a : Space) : (label q a).re = Real.cos (q * a 2) * a 0 + Real.sin (q * a 2) * a 1 := by
  simp only [label, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem label_im (a : Space) : (label q a).im = Real.cos (q * a 2) * a 1 - Real.sin (q * a 2) * a 0 := by
  simp only [label, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem labelDeriv_re (x w : Space) : (labelDeriv q x w).re
    = Real.cos (q * x 2) * (w 0 + q * w 2 * x 1) + Real.sin (q * x 2) * (w 1 - q * w 2 * x 0) := by
  simp only [labelDeriv, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem labelDeriv_im (x w : Space) : (labelDeriv q x w).im
    = Real.cos (q * x 2) * (w 1 - q * w 2 * x 0) - Real.sin (q * x 2) * (w 0 + q * w 2 * x 1) := by
  simp only [labelDeriv, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun a : Space => a i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff

theorem contDiff_label (q : ℝ) : ContDiff ℝ ∞ (label q) := by
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  have h2 : ContDiff ℝ ∞ fun a : Space => q * a 2 := contDiff_const.mul (contDiff_coord 2)
  unfold label
  exact (Complex.ofRealCLM.contDiff.comp ((h2.cos.mul h0).add (h2.sin.mul h1))).add
    ((Complex.ofRealCLM.contDiff.comp ((h2.cos.mul h1).sub (h2.sin.mul h0))).mul contDiff_const)

theorem fderiv_label (x w : Space) : fderiv ℝ (label q) x w = labelDeriv q x w := by
  refine fderiv_line ((contDiff_label q).differentiable (by simp) x) ?_
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (x + t • w) i) (w i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (x i)
  have hz : ∀ i : Fin 3, (x + (0 : ℝ) • w) i = x i := fun i => by simp
  have h2 := (hc 2).const_mul q
  have hre := (h2.cos.fun_mul (hc 0)).fun_add (h2.sin.fun_mul (hc 1))
  have him := (h2.cos.fun_mul (hc 1)).fun_sub (h2.sin.fun_mul (hc 0))
  refine (hre.ofReal_comp.fun_add (him.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  simp only [hz]
  rw [labelDeriv]
  refine congrArg₂ (fun u v : ℝ => (u : ℂ) + (v : ℂ) * Complex.I) ?_ ?_ <;> ring

theorem dot_label (a : Space) : dot (label q a) (label q a) = a 0 ^ 2 + a 1 ^ 2 := by
  rw [dot, label_re, label_im]
  linear_combination (a 0 ^ 2 + a 1 ^ 2) * Real.cos_sq_add_sin_sq (q * a 2)

theorem norm_label_le (hR : 0 < R) {a : Space} (ha : a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2) : ‖label q a‖ ≤ R := by
  refine abs_le_of_sq_le_sq' ?_ hR.le |>.2
  rw [← dot_self, dot_label]
  exact ha

theorem crs_label (x w : Space) :
    crs (label q x) (labelDeriv q x w) = x 0 * w 1 - x 1 * w 0 - q * (x 0 ^ 2 + x 1 ^ 2) * w 2 := by
  rw [crs, label_re, label_im, labelDeriv_re, labelDeriv_im]
  linear_combination (x 0 * w 1 - x 1 * w 0 - q * (x 0 ^ 2 + x 1 ^ 2) * w 2)
    * Real.cos_sq_add_sin_sq (q * x 2)

/-- The label changes by at most `√(1 + q² R²)` times the length of a displacement. -/
theorem norm_labelDeriv_le {K : ℝ} (hK0 : 0 ≤ K) (hK : K ^ 2 = 1 + q ^ 2 * R ^ 2) {x : Space}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2) (w : Space) : ‖labelDeriv q x w‖ ≤ K * ‖w‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← dot_self, dot, labelDeriv_re, labelDeriv_im, mul_pow, hK, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 := Real.cos_sq_add_sin_sq (q * x 2)
  have h2 : (Real.cos (q * x 2) * (w 0 + q * w 2 * x 1) + Real.sin (q * x 2) * (w 1 - q * w 2 * x 0))
        * (Real.cos (q * x 2) * (w 0 + q * w 2 * x 1) + Real.sin (q * x 2) * (w 1 - q * w 2 * x 0))
      + (Real.cos (q * x 2) * (w 1 - q * w 2 * x 0) - Real.sin (q * x 2) * (w 0 + q * w 2 * x 1))
        * (Real.cos (q * x 2) * (w 1 - q * w 2 * x 0) - Real.sin (q * x 2) * (w 0 + q * w 2 * x 1))
      = (w 0 + q * w 2 * x 1) ^ 2 + (w 1 - q * w 2 * x 0) ^ 2 := by
    linear_combination ((w 0 + q * w 2 * x 1) ^ 2 + (w 1 - q * w 2 * x 0) ^ 2) * h1
  rw [h2]
  have h3 : (1 + q ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
      - ((w 0 + q * w 2 * x 1) ^ 2 + (w 1 - q * w 2 * x 0) ^ 2)
      = (w 2 - q * (w 0 * x 1 - w 1 * x 0)) ^ 2 + q ^ 2 * (w 0 * x 0 + w 1 * x 1) ^ 2 := by ring
  have h4 : (1 + q ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
      ≤ (1 + q ^ 2 * R ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by gcongr
  nlinarith [sq_nonneg (w 2 - q * (w 0 * x 1 - w 1 * x 0)), mul_nonneg (sq_nonneg q) (sq_nonneg (w 0 * x 0 + w 1 * x 1))]

/-! ### The field and its vector potential in terms of the label -/

theorem field_apply (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {a : Space} (ha : a ∈ P.region.carrier) :
    P.field a 0 = -(a 1 * (q * (Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))))) ∧
      P.field a 1 = a 0 * (q * (Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2)))) ∧
      P.field a 2 = Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2)) := by
  rw [hr.field_eq a ha, Rope.ropeField_apply]
  exact ⟨rfl, rfl, rfl⟩

/-- The label is constant along the field. -/
theorem labelDeriv_field (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {a : Space} (ha : a ∈ P.region.carrier) :
    labelDeriv q a (P.field a) = 0 := by
  obtain ⟨h0, h1, h2⟩ := field_apply hr ha
  apply Complex.ext
  · rw [labelDeriv_re, h0, h1, h2, Complex.zero_re]; ring
  · rw [labelDeriv_im, h0, h1, h2, Complex.zero_im]; ring

/-- The scalar product with `B₀ - 2 q A₀` in terms of the form of `RopeTwist`. -/
theorem inner_field_sub (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {x : Space} (hx : x ∈ P.region.carrier)
    (w : Space) : inner ℝ (P.field x - (2 * q) • ropePotential Bc q x) w
      = coef Bc q (label q x) * crs (label q x) (labelDeriv q x w) + Bc * w 2 := by
  obtain ⟨h0, h1, h2⟩ := field_apply hr hx
  have hpos : 1 + q ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by positivity
  rw [coef_eq, dot_label, crs_label, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.smul_apply, h0, h1, h2, ropePotential, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  generalize (∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * σ)⁻¹) = I
  field_simp
  ring

/-! ### The functions on the plasma -/

/-- The plasma is a rope with the field of Gold and Hoyle, `X` is a map of the plasma, and `B₀ + b` is the field that `X`
transports. -/
structure Setup (P : Plasma) (R L Bc q K : ℝ) (X b : Space → Space) : Prop where
  hR : 0 < R
  hL : 0 < L
  hB : 0 < Bc
  hP : P.IsBalanced
  hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)
  hK0 : 0 < K
  hK : K ^ 2 = 1 + q ^ 2 * R ^ 2
  hX : P.region.IsPlasmaMap X
  hb : ContinuousOn b P.region.carrier
  h : ∀ p ∈ P.region.carrier, fderiv ℝ X p (P.field p) = (fderiv ℝ X p).det • (P.field (X p) + b (X p))

/-- The difference of the labels of the transported point and of the point. -/
noncomputable def shift (q : ℝ) (X : Space → Space) (a : Space) : ℂ := label q (X a) - label q a

/-- The derivative of the label of the transported point along the field. -/
noncomputable def along (P : Plasma) (q : ℝ) (X : Space → Space) (a : Space) : ℂ :=
  labelDeriv q (X a) (fderiv ℝ X a (P.field a))

/-- The integral of the density over a thin triangle. -/
noncomputable def triangle (Bc q : ℝ) (x : ℂ × ℂ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, dens Bc q (dot (x.1 + σ • (x.2 - x.1)) (x.1 + σ • (x.2 - x.1))) * σ

theorem contDiff_triangle (Bc q : ℝ) : ContDiff ℝ ∞ (triangle Bc q) := by
  have h2 : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × ℝ => z.1.1 + z.2 • (z.1.2 - z.1.1) :=
    (contDiff_fst.comp contDiff_fst).add
      (contDiff_snd.smul ((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst)))
  have h1 : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × ℝ =>
      dens Bc q (dot (z.1.1 + z.2 • (z.1.2 - z.1.1)) (z.1.1 + z.2 • (z.1.2 - z.1.1))) * z.2 :=
    (contDiff_dens (contDiff_dot h2 h2) fun z => dot_self_nonneg _).mul contDiff_snd
  exact ParameterIntegral.contDiff_integral h1 0 1

theorem abs_crs_le (u v : ℂ) : |crs u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← dot_self, ← dot_self, crs, dot, dot]
  nlinarith [sq_nonneg (u.re * v.re + u.im * v.im)]

theorem abs_dot_le (u v : ℂ) : |dot u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← dot_self, ← dot_self, dot, dot, dot]
  nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]

theorem hasFDerivAt_label (q : ℝ) (x : Space) : HasFDerivAt (label q) (fderiv ℝ (label q) x) x :=
  ((contDiff_label q).differentiable (by simp) x).hasFDerivAt

namespace Setup

variable {K : ℝ} {X b : Space → Space} (hs : Setup P R L Bc q K X b)

include hs

theorem cell_eq : P.region.cell = P.region.carrier := by rw [hs.hr.region_eq]; rfl

theorem mem {a : Space} (ha : a ∈ P.region.carrier) : a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L :=
  (Rope.mem_carrier hs.hr).1 ha

theorem map_mem {a : Space} (ha : a ∈ P.region.carrier) : X a ∈ P.region.carrier := hs.hX.bijOn.mapsTo ha

theorem period_eq {p : Space} (hp : p ∈ P.region.periods) : p = 0 := by
  rw [hs.hr.region_eq] at hp
  exact AddSubgroup.mem_bot.1 hp

theorem isBounded : Bornology.IsBounded P.region.cell := by
  rw [hs.cell_eq, hs.hr.region_eq]; exact isBounded_cylinder R L

theorem measurableSet : MeasurableSet P.region.carrier := hs.hP.region_regular.isClosed.measurableSet

theorem integrableOn {f : Space → ℝ} (hf : ContinuousOn f P.region.carrier) : IntegrableOn f P.region.carrier := by
  have h1 := hs.hP.region_regular.integrableOn_cell hs.isBounded hf
  rwa [hs.cell_eq] at h1

theorem integral_map (f : Space → ℝ) :
    ∫ a in P.region.carrier, f (X a) * (fderiv ℝ X a).det = ∫ a in P.region.carrier, f a := by
  have h1 := integral_comp_mul_det hs.hP.region_regular hs.hX (f := f) fun a _ p hp => by
    rw [hs.period_eq hp, add_zero]
  rwa [hs.cell_eq] at h1

theorem integral_along_eq_zero {f : Space → ℝ} (hf : SmoothUpTo P.region.carrier f)
    (h0 : ∀ a ∈ P.region.held, f a = 0) : ∫ a in P.region.carrier, fderiv ℝ f a (P.field a) = 0 := by
  have h1 := integral_fderiv_field_eq_zero hs.hP hs.isBounded hf
    (fun a _ p hp => by rw [hs.period_eq hp, add_zero]) h0
  rwa [hs.cell_eq] at h1

theorem smooth_label_map : SmoothUpTo P.region.carrier fun a => label q (X a) :=
  smoothUpTo_comp (contDiff_label q) hs.hX.smooth

theorem smooth_shift : SmoothUpTo P.region.carrier (shift q X) :=
  smoothUpTo_comp (g := fun x : ℂ × ℂ => x.1 - x.2) (contDiff_fst.sub contDiff_snd)
    (smoothUpTo_prodMk hs.smooth_label_map ((contDiff_label q).smoothUpTo _))

theorem hasFDerivAt_map {a : Space} (ha : a ∈ P.region.carrier) : HasFDerivAt X (fderiv ℝ X a) a :=
  (hs.hX.smooth.differentiableAt ha).hasFDerivAt

theorem hasFDerivAt_label_map {a : Space} (ha : a ∈ P.region.carrier) :
    HasFDerivAt (fun a => label q (X a)) ((fderiv ℝ (label q) (X a)).comp (fderiv ℝ X a)) a :=
  (hasFDerivAt_label q (X a)).comp a (hs.hasFDerivAt_map ha)

theorem norm_along_le {a : Space} (ha : a ∈ P.region.carrier) :
    ‖along P q X a‖ ≤ K * ((fderiv ℝ X a).det * ‖b (X a)‖) := by
  have hJ := hs.hX.det_pos a ha
  have h1 : along P q X a = (fderiv ℝ X a).det • labelDeriv q (X a) (b (X a)) := by
    rw [along, hs.h a ha, ← fderiv_label, map_smul, map_add, fderiv_label, labelDeriv_field hs.hr (hs.map_mem ha),
      zero_add, fderiv_label]
  rw [h1, norm_smul, Real.norm_of_nonneg hJ.le]
  calc (fderiv ℝ X a).det * ‖labelDeriv q (X a) (b (X a))‖ ≤ (fderiv ℝ X a).det * (K * ‖b (X a)‖) :=
        mul_le_mul_of_nonneg_left (norm_labelDeriv_le hs.hK0.le hs.hK (hs.mem (hs.map_mem ha)).1 _) hJ.le
    _ = K * ((fderiv ℝ X a).det * ‖b (X a)‖) := by ring

theorem norm_shift_le {a : Space} (ha : a ∈ P.region.carrier) : ‖shift q X a‖ ≤ 2 * R := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_label_le (q := q) hs.hR (hs.mem (hs.map_mem ha)).1
  have h2 := norm_label_le (q := q) hs.hR (hs.mem ha).1
  linarith

/-! ### Three functions that vanish on the held walls -/

theorem integral_chord : ∫ a in P.region.carrier, (coef Bc q (label q (X a)) * crs (label q (X a)) (along P q X a)
    - triangle Bc q (label q a, label q (X a)) * crs (shift q X a) (along P q X a)) = 0 := by
  have h1 : SmoothUpTo P.region.carrier fun a => chord Bc q (label q a, label q (X a)) :=
    smoothUpTo_comp (contDiff_chord Bc q) (smoothUpTo_prodMk ((contDiff_label q).smoothUpTo _) hs.smooth_label_map)
  have h2 := hs.integral_along_eq_zero h1 fun a ha => by
    rw [hs.hX.held a ha, chord, crs]
    ring
  rw [← h2]
  refine setIntegral_congr_fun hs.measurableSet fun a ha => ?_
  have h3 := ((contDiff_chord Bc q).differentiable (by simp) (label q a, label q (X a))).hasFDerivAt.comp a
    ((hasFDerivAt_label q a).prodMk (hs.hasFDerivAt_label_map ha))
  have h4 : ((fderiv ℝ (label q) a).prod ((fderiv ℝ (label q) (X a)).comp (fderiv ℝ X a))) (P.field a)
      = (0, along P q X a) := by
    refine Prod.ext ?_ ?_
    · change fderiv ℝ (label q) a (P.field a) = 0
      rw [fderiv_label, labelDeriv_field hs.hr ha]
    · change fderiv ℝ (label q) (X a) (fderiv ℝ X a (P.field a)) = along P q X a
      rw [fderiv_label, along]
  have h5 : fderiv ℝ (fun a => chord Bc q (label q a, label q (X a))) a (P.field a)
      = fderiv ℝ (chord Bc q) (label q a, label q (X a)) (0, along P q X a) := by
    rw [← h4]
    exact congrArg (fun M : Space →L[ℝ] ℝ => M (P.field a)) h3.fderiv
  exact (h5.trans (fderiv_chord Bc q _ _ _)).symm

theorem hasFDerivAt_height {a : Space} (ha : a ∈ P.region.carrier) : HasFDerivAt (fun a => X a 2)
    ((EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).comp (fderiv ℝ X a)) a :=
  (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).hasFDerivAt.comp a (hs.hasFDerivAt_map ha)

theorem integral_height : ∫ a in P.region.carrier, (fderiv ℝ X a (P.field a) 2 - P.field a 2) = 0 := by
  have h1 : SmoothUpTo P.region.carrier fun a => X a 2 - a 2 :=
    smoothUpTo_comp (g := fun x : Space × Space => x.1 2 - x.2 2)
      (((contDiff_coord 2).comp contDiff_fst).sub ((contDiff_coord 2).comp contDiff_snd))
      (smoothUpTo_prodMk hs.hX.smooth (contDiff_id.smoothUpTo _))
  rw [← hs.integral_along_eq_zero h1 fun a ha => by rw [hs.hX.held a ha, sub_self]]
  refine setIntegral_congr_fun hs.measurableSet fun a ha => ?_
  have h2 := (hs.hasFDerivAt_height ha).fun_sub (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).hasFDerivAt
  exact (congrArg (fun M : Space →L[ℝ] ℝ => M (P.field a)) h2.fderiv).symm

theorem hasDerivAt_line {a : Space} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    {f' : Space →L[ℝ] E} (hf : HasFDerivAt f f' a) (w : Space) :
    HasDerivAt (fun t : ℝ => f (a + t • w)) (f' w) 0 := by
  have hline : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have h1 : HasFDerivAt f f' (a + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
  exact h1.comp_hasDerivAt (0 : ℝ) hline

theorem integral_weight : ∫ a in P.region.carrier, (fderiv ℝ X a (P.field a) 2 * dot (shift q X a) (shift q X a)
    + (X a 2 - L / 2) * (2 * dot (shift q X a) (along P q X a))) = 0 := by
  have h1 : SmoothUpTo P.region.carrier fun a => (X a 2 - L / 2) * dot (shift q X a) (shift q X a) :=
    smoothUpTo_comp (g := fun x : Space × ℂ => (x.1 2 - L / 2) * dot x.2 x.2)
      ((((contDiff_coord 2).comp contDiff_fst).sub contDiff_const).mul (contDiff_dot contDiff_snd contDiff_snd))
      (smoothUpTo_prodMk hs.hX.smooth hs.smooth_shift)
  rw [← hs.integral_along_eq_zero h1 fun a ha => by
    rw [shift, hs.hX.held a ha, sub_self, dot]; simp]
  refine setIntegral_congr_fun hs.measurableSet fun a ha => ?_
  have h2 : HasDerivAt (fun t : ℝ => X (a + t • P.field a) 2) (fderiv ℝ X a (P.field a) 2) 0 :=
    hs.hasDerivAt_line (hs.hasFDerivAt_height ha) (P.field a)
  have h3 : HasDerivAt (fun t : ℝ => shift q X (a + t • P.field a)) (along P q X a) 0 := by
    refine (hs.hasDerivAt_line ((hs.hasFDerivAt_label_map ha).fun_sub (hasFDerivAt_label q a))
      (P.field a)).congr_deriv ?_
    change fderiv ℝ (label q) (X a) (fderiv ℝ X a (P.field a)) - fderiv ℝ (label q) a (P.field a) = along P q X a
    rw [fderiv_label, fderiv_label, labelDeriv_field hs.hr ha, sub_zero, along]
  have hre : HasDerivAt (fun t : ℝ => (shift q X (a + t • P.field a)).re) (along P q X a).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have him : HasDerivAt (fun t : ℝ => (shift q X (a + t • P.field a)).im) (along P q X a).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have h4 := (h2.sub_const (L / 2)).fun_mul ((hre.fun_mul hre).fun_add (him.fun_mul him))
  refine (fderiv_line (h1.differentiableAt ha) (h4.congr_deriv ?_)).symm
  rw [zero_smul, add_zero, dot, dot]
  ring

/-! ### Continuity -/

theorem continuousOn_det : ContinuousOn (fun a => (fderiv ℝ X a).det) P.region.carrier := hs.hX.continuousOn_det

theorem continuousOn_norm : ContinuousOn (fun a => ‖b (X a)‖) P.region.carrier :=
  (hs.hb.comp hs.hX.smooth.continuousOn fun _ ha => hs.map_mem ha).norm

theorem continuousOn_map_field : ContinuousOn (fun a => fderiv ℝ X a (P.field a)) P.region.carrier :=
  hs.hX.smooth.continuousOn_fderiv.clm_apply hs.hP.smooth_field.continuousOn

theorem continuousOn_coord {f : Space → Space} (hf : ContinuousOn f P.region.carrier) (i : Fin 3) :
    ContinuousOn (fun a => f a i) P.region.carrier := (contDiff_coord i).continuous.comp_continuousOn hf

theorem continuousOn_along : ContinuousOn (along P q X) P.region.carrier := by
  have h1 : ContinuousOn (fun a => fderiv ℝ (label q) (X a) (fderiv ℝ X a (P.field a))) P.region.carrier :=
    (((contDiff_label q).continuous_fderiv (by simp)).comp_continuousOn hs.hX.smooth.continuousOn).clm_apply
      hs.continuousOn_map_field
  exact h1.congr fun a _ => (fderiv_label _ _).symm

theorem continuousOn_crs {u v : Space → ℂ} (hu : ContinuousOn u P.region.carrier)
    (hv : ContinuousOn v P.region.carrier) : ContinuousOn (fun a => crs (u a) (v a)) P.region.carrier :=
  ((Complex.continuous_re.comp_continuousOn hu).mul (Complex.continuous_im.comp_continuousOn hv)).sub
    ((Complex.continuous_im.comp_continuousOn hu).mul (Complex.continuous_re.comp_continuousOn hv))

theorem continuousOn_dot {u v : Space → ℂ} (hu : ContinuousOn u P.region.carrier)
    (hv : ContinuousOn v P.region.carrier) : ContinuousOn (fun a => dot (u a) (v a)) P.region.carrier :=
  ((Complex.continuous_re.comp_continuousOn hu).mul (Complex.continuous_re.comp_continuousOn hv)).add
    ((Complex.continuous_im.comp_continuousOn hu).mul (Complex.continuous_im.comp_continuousOn hv))

theorem continuousOn_coef : ContinuousOn (fun a => coef Bc q (label q (X a)) * crs (label q (X a)) (along P q X a))
    P.region.carrier :=
  ((contDiff_coef Bc q).continuous.comp_continuousOn hs.smooth_label_map.continuousOn).mul
    (hs.continuousOn_crs hs.smooth_label_map.continuousOn hs.continuousOn_along)

theorem continuousOn_triangle : ContinuousOn (fun a => triangle Bc q (label q a, label q (X a))
    * crs (shift q X a) (along P q X a)) P.region.carrier :=
  ((contDiff_triangle Bc q).continuous.comp_continuousOn
    ((contDiff_label q).continuous.continuousOn.prodMk hs.smooth_label_map.continuousOn)).mul
      (hs.continuousOn_crs hs.smooth_shift.continuousOn hs.continuousOn_along)

/-! ### The integral over thin triangles -/

theorem integral_eq : ∫ p in P.region.carrier, inner ℝ (P.field p - (2 * q) • ropePotential Bc q p) (b p)
    = ∫ a in P.region.carrier, triangle Bc q (label q a, label q (X a)) * crs (shift q X a) (along P q X a) := by
  have h1 : ∀ x ∈ P.region.carrier, inner ℝ (P.field x - (2 * q) • ropePotential Bc q x) (P.field x)
      = Bc * P.field x 2 := fun x hx => by
    rw [inner_field_sub hs.hr hx, labelDeriv_field hs.hr hx, crs]
    simp
  rw [← hs.integral_map fun p => inner ℝ (P.field p - (2 * q) • ropePotential Bc q p) (b p)]
  have h2 : ∀ a ∈ P.region.carrier, inner ℝ (P.field (X a) - (2 * q) • ropePotential Bc q (X a)) (b (X a))
        * (fderiv ℝ X a).det
      = (coef Bc q (label q (X a)) * crs (label q (X a)) (along P q X a) + Bc * fderiv ℝ X a (P.field a) 2)
        - Bc * (P.field (X a) 2 * (fderiv ℝ X a).det) := by
    intro a ha
    have h3 : inner ℝ (P.field (X a) - (2 * q) • ropePotential Bc q (X a)) (fderiv ℝ X a (P.field a))
        = coef Bc q (label q (X a)) * crs (label q (X a)) (along P q X a) + Bc * fderiv ℝ X a (P.field a) 2 :=
      inner_field_sub hs.hr (hs.map_mem ha) _
    rw [← h3, hs.h a ha, inner_smul_right, inner_add_right, h1 _ (hs.map_mem ha)]
    ring
  rw [setIntegral_congr_fun hs.measurableSet h2]
  have hf2 : ContinuousOn (fun a => P.field a 2) P.region.carrier :=
    hs.continuousOn_coord hs.hP.smooth_field.continuousOn 2
  have hV2 := hs.continuousOn_coord hs.continuousOn_map_field 2
  have hfX : ContinuousOn (fun a => P.field (X a) 2 * (fderiv ℝ X a).det) P.region.carrier :=
    (hf2.comp hs.hX.smooth.continuousOn fun _ ha => hs.map_mem ha).mul hs.continuousOn_det
  have h4 := hs.integral_map fun a => P.field a 2
  have i1 := hs.integrableOn hs.continuousOn_coef
  have i2 := hs.integrableOn hV2
  have i3 := hs.integrableOn hfX
  have hchord := hs.integral_chord
  have hheight := hs.integral_height
  rw [integral_sub i1 (hs.integrableOn hs.continuousOn_triangle)] at hchord
  rw [integral_sub i2 (hs.integrableOn hf2)] at hheight
  have i4 : IntegrableOn (fun a => coef Bc q (label q (X a)) * crs (label q (X a)) (along P q X a)
      + Bc * fderiv ℝ X a (P.field a) 2) P.region.carrier := i1.add (i2.const_mul Bc)
  rw [integral_sub i4 (i3.const_mul Bc), integral_add i1 (i2.const_mul Bc),
    integral_const_mul, integral_const_mul, h4]
  linear_combination hchord + Bc * hheight

/-! ### The estimates -/

theorem abs_integral_triangle_le :
    |∫ a in P.region.carrier, triangle Bc q (label q a, label q (X a)) * crs (shift q X a) (along P q X a)|
      ≤ |q| * Bc * (q ^ 2 * R ^ 2) * K
        * ∫ a in P.region.carrier, (fderiv ℝ X a).det * (‖shift q X a‖ * ‖b (X a)‖) := by
  have hCc : ContinuousOn (fun a => (fderiv ℝ X a).det * (‖shift q X a‖ * ‖b (X a)‖)) P.region.carrier :=
    hs.continuousOn_det.mul (hs.smooth_shift.continuousOn.norm.mul hs.continuousOn_norm)
  have hB := hs.hB
  have hK0 := hs.hK0
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine setIntegral_mono_on (hs.integrableOn hs.continuousOn_triangle.abs)
    ((hs.integrableOn hCc).const_mul _) hs.measurableSet fun a ha => ?_
  rw [abs_mul]
  have h2 : |triangle Bc q (label q a, label q (X a))| ≤ |q| * Bc * (q ^ 2 * R ^ 2) :=
    abs_triangle_le hs.hB (norm_label_le hs.hR (hs.mem ha).1) (norm_label_le hs.hR (hs.mem (hs.map_mem ha)).1)
  calc |triangle Bc q (label q a, label q (X a))| * |crs (shift q X a) (along P q X a)|
      ≤ |q| * Bc * (q ^ 2 * R ^ 2) * (‖shift q X a‖ * (K * ((fderiv ℝ X a).det * ‖b (X a)‖))) := by
        refine mul_le_mul h2 ((abs_crs_le _ _).trans ?_) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (hs.norm_along_le ha) (norm_nonneg _)
    _ = _ := by ring

/-- The inequality at a point, from which the second estimate follows. -/
theorem weight_le {a : Space} (ha : a ∈ P.region.carrier) :
    Bc / K ^ 2 * ((fderiv ℝ X a).det * ‖shift q X a‖ ^ 2)
      ≤ (fderiv ℝ X a (P.field a) 2 * dot (shift q X a) (shift q X a)
          + (X a 2 - L / 2) * (2 * dot (shift q X a) (along P q X a)))
        + (2 * R + L * K) * ((fderiv ℝ X a).det * (‖shift q X a‖ * ‖b (X a)‖)) := by
  have hXa := hs.mem (hs.map_mem ha)
  have hJa := hs.hX.det_pos a ha
  have hB := hs.hB
  have hL := hs.hL
  have hK0 := hs.hK0
  have hg := hs.norm_shift_le ha
  have hd := hs.norm_along_le ha
  set J := (fderiv ℝ X a).det with hJ
  set η := ‖b (X a)‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  set g := shift q X a with hgdef
  have h4 : J * (Bc / K ^ 2 - η) ≤ fderiv ℝ X a (P.field a) 2 := by
    rw [hs.h a ha, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, (field_apply hs.hr (hs.map_mem ha)).2.2]
    refine mul_le_mul_of_nonneg_left ?_ hJa.le
    have h5 : Bc / K ^ 2 ≤ Bc / (1 + q ^ 2 * (X a 0 ^ 2 + X a 1 ^ 2)) := by
      rw [hs.hK]
      have := hXa.1
      gcongr
    have h7 : |b (X a) 2| ≤ ‖b (X a)‖ := by simpa using PiLp.norm_apply_le (b (X a)) 2
    have h6 := (abs_le.1 h7).1
    linarith
  have h5 : -(L * (‖g‖ * (K * (J * η)))) ≤ (X a 2 - L / 2) * (2 * dot g (along P q X a)) := by
    have h6 : |(X a 2 - L / 2) * (2 * dot g (along P q X a))| ≤ L / 2 * (2 * (‖g‖ * (K * (J * η)))) := by
      rw [abs_mul, abs_mul, abs_two]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rw [abs_le]; constructor <;> linarith [hXa.2.1, hXa.2.2]
      · refine mul_le_mul_of_nonneg_left ((abs_dot_le _ _).trans ?_) zero_le_two
        exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    have h7 := (abs_le.1 h6).1
    linarith
  have h6 : J * (Bc / K ^ 2 - η) * ‖g‖ ^ 2 ≤ fderiv ℝ X a (P.field a) 2 * dot g g := by
    rw [dot_self]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h7 : J * η * ‖g‖ * ‖g‖ ≤ J * η * ‖g‖ * (2 * R) := mul_le_mul_of_nonneg_left hg (by positivity)
  linarith

theorem weighted_estimate : Bc / K ^ 2 * (∫ a in P.region.carrier, (fderiv ℝ X a).det * ‖shift q X a‖ ^ 2)
    ≤ (2 * R + L * K) * ∫ a in P.region.carrier, (fderiv ℝ X a).det * (‖shift q X a‖ * ‖b (X a)‖) := by
  have hgc := hs.smooth_shift.continuousOn
  have i1 := hs.integrableOn (hs.continuousOn_det.mul (hgc.norm.mul hs.continuousOn_norm))
  have i2 := hs.integrableOn (hs.continuousOn_det.mul (hgc.norm.pow 2))
  have i3 := hs.integrableOn (((hs.continuousOn_coord hs.continuousOn_map_field 2).mul
    (hs.continuousOn_dot hgc hgc)).add (((hs.continuousOn_coord hs.hX.smooth.continuousOn 2).sub
      (continuousOn_const (c := L / 2))).mul ((continuousOn_const (c := (2 : ℝ))).mul
        (hs.continuousOn_dot hgc hs.continuousOn_along))))
  have h := setIntegral_mono_on (i2.const_mul (Bc / K ^ 2)) (i3.add (i1.const_mul (2 * R + L * K)))
    hs.measurableSet fun a ha => hs.weight_le ha
  have h1 := hs.integral_weight
  rw [integral_const_mul] at h
  refine h.trans (le_of_eq ?_)
  refine (integral_add i3 (i1.const_mul (2 * R + L * K))).trans ?_
  rw [integral_const_mul]
  refine (congrArg (· + _) h1).trans (zero_add _)

end Setup

end RopeTransport

open RopeTwist RopeTransport

/-- The term of second order: the integral of `(B₀ - 2 q A₀) · b`, where `B₀ + b` is the transported field. -/
theorem abs_integral_le_of_isRope (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc) (hP : P.IsBalanced)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {ε K : ℝ} (hε : ε = |q| * R) (hK : K = √(1 + ε ^ 2))
    {X : Space → Space} (hX : P.region.IsAdmissible X) {b : Space → Space} (hb : ContinuousOn b P.region.carrier)
    (h : ∀ p ∈ P.region.carrier, fderiv ℝ X p (P.field p) = (fderiv ℝ X p).det • (P.field (X p) + b (X p))) :
    2 * |∫ p in P.region.carrier, inner ℝ (P.field p - (2 * q) • ropePotential Bc q p) (b p)| ≤
      2 * ε ^ 2 * K ^ 3 * (K * |q * L| + 2 * ε) * ∫ p in P.region.carrier, ‖b p‖ ^ 2 := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hεsq : ε ^ 2 = q ^ 2 * R ^ 2 := by rw [hε, mul_pow, sq_abs]
  have hs : Setup P R L Bc q K X b :=
    ⟨hR, hL, hB, hP, hr, hK0, by rw [hK, Real.sq_sqrt (by positivity), hεsq], hX.1, hb, h⟩
  have h1 := hs.abs_integral_triangle_le
  have h2 := hs.weighted_estimate
  have hgc := hs.smooth_shift.continuousOn
  have i1 := hs.integrableOn (hs.continuousOn_det.mul (hgc.norm.mul hs.continuousOn_norm))
  have i2 := hs.integrableOn (hs.continuousOn_det.mul (hgc.norm.pow 2))
  have i3 := hs.integrableOn (hs.continuousOn_det.mul (hs.continuousOn_norm.pow 2))
  have hE : ∫ p in P.region.carrier, ‖b p‖ ^ 2 = ∫ a in P.region.carrier, (fderiv ℝ X a).det * ‖b (X a)‖ ^ 2 := by
    rw [← hs.integral_map fun p => ‖b p‖ ^ 2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
  -- the arithmetic of the last step, without square roots
  set κ := (2 * R + L * K) * K ^ 2 / Bc with hκ
  have hκ0 : 0 < κ := by positivity
  have h4 := setIntegral_mono_on (i1.const_mul 2) ((i2.const_mul κ⁻¹).add (i3.const_mul κ)) hs.measurableSet
    fun a ha => by
      have h5 : 2 * (‖shift q X a‖ * ‖b (X a)‖) ≤ κ⁻¹ * ‖shift q X a‖ ^ 2 + κ * ‖b (X a)‖ ^ 2 := by
        have h6 : κ⁻¹ * ‖shift q X a‖ ^ 2 + κ * ‖b (X a)‖ ^ 2 - 2 * (‖shift q X a‖ * ‖b (X a)‖)
            = κ⁻¹ * (‖shift q X a‖ - κ * ‖b (X a)‖) ^ 2 := by
          field_simp
          ring
        have h7 : 0 ≤ κ⁻¹ * (‖shift q X a‖ - κ * ‖b (X a)‖) ^ 2 := by positivity
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (hs.hX.det_pos a ha).le
      have h7 : 2 * ((fderiv ℝ X a).det * (‖shift q X a‖ * ‖b (X a)‖))
          ≤ κ⁻¹ * ((fderiv ℝ X a).det * ‖shift q X a‖ ^ 2) + κ * ((fderiv ℝ X a).det * ‖b (X a)‖ ^ 2) := by
        linarith
      exact h7
  have h5 := h4.trans (le_of_eq (integral_add (i2.const_mul κ⁻¹) (i3.const_mul κ)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at h5
  rw [hs.integral_eq, hE]
  generalize (∫ a in P.region.carrier, (fderiv ℝ X a).det * (‖shift q X a‖ * ‖b (X a)‖)) = C at h1 h2 h5
  generalize (∫ a in P.region.carrier, (fderiv ℝ X a).det * ‖shift q X a‖ ^ 2) = G at h2 h5
  generalize (∫ a in P.region.carrier, (fderiv ℝ X a).det * ‖b (X a)‖ ^ 2) = E at h5 ⊢
  have h6 : κ⁻¹ * G ≤ C := by
    have h7 : κ⁻¹ * G = (2 * R + L * K)⁻¹ * (Bc / K ^ 2 * G) := by rw [hκ]; field_simp
    rw [h7, inv_mul_le_iff₀ (by positivity)]
    exact h2
  have h7 : C ≤ κ * E := by linarith
  have h8 : |q| * Bc * (q ^ 2 * R ^ 2) * K * C ≤ |q| * Bc * (q ^ 2 * R ^ 2) * K * (κ * E) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : 2 * (|q| * Bc * (q ^ 2 * R ^ 2) * K * (κ * E)) = 2 * ε ^ 2 * K ^ 3 * (K * |q * L| + 2 * ε) * E := by
    rw [hκ, hεsq, abs_mul, abs_of_pos hL, hε]
    field_simp
    ring
  linarith

end PlasmaEnergy
