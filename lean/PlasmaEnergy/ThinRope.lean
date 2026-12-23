-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FrozenPotential
public import PlasmaEnergy.ChordPotential
public import PlasmaEnergy.RopeTransport

public section

/-!
# Proposition 15: thin ropes

A thin rope with the field of Gold and Hoyle in a rigid cylinder cannot lose magnetic energy by ideal motion, even if it is
twisted by more than half a turn. The proof uses the conservation of helicity. The vector potential that the paper takes
from the integral of Biot and Savart is replaced here by one that is given by integrals along chords of the cylinder; its
bound `2 R` is smaller than the bound `π R` of the paper.
-/

open scoped ContDiff Topology Gradient
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {R L Bc q : ℝ}

namespace ThinRope

open RopeTransport

/-! ### The curl of a smooth field -/

theorem smoothUpTo_curl {D : Set Space} {a : Space → Space} (ha : SmoothUpTo D a) : SmoothUpTo D (curl a) := by
  obtain ⟨U, hU, hD, h⟩ := ha
  refine ⟨U, hU, hD, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ a) U := h.fderiv_of_isOpen hU (by simp)
  have h2 : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x (EuclideanSpace.single i 1) j) U := fun i j =>
    (contDiff_coord j).comp_contDiffOn (h1.clm_apply contDiffOn_const)
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (h2 1 2).sub (h2 2 1)
  · exact (h2 2 0).sub (h2 0 2)
  · exact (h2 0 1).sub (h2 1 0)

/-- The curl of a smooth field is divergence-free. -/
theorem trace_curl {D : Set Space} {a : Space → Space} (ha : SmoothUpTo D a) {p : Space} (hp : p ∈ D) :
    LinearMap.trace ℝ Space (fderiv ℝ (curl a) p) = 0 := by
  have hat : ContDiffAt ℝ ∞ a p := ha.contDiffAt hp
  have hsymm : IsSymmSndFDerivAt ℝ a p := hat.isSymmSndFDerivAt (by simp)
  have hD2 : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) p) p :=
    ((hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hc : ∀ i j : Fin 3, HasFDerivAt (fun x => fderiv ℝ a x (EuclideanSpace.single i 1) j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single i 1)).comp (fderiv ℝ (fderiv ℝ a) p))) p :=
    fun i j => (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).hasFDerivAt.comp p
      ((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single i 1 : Space)).hasFDerivAt.comp p hD2)
  have hF : DifferentiableAt ℝ (curl a) p := (smoothUpTo_curl ha).differentiableAt hp
  have hcomp : ∀ (i : Fin 3) (v : Space), fderiv ℝ (curl a) p v i = fderiv ℝ (fun x => curl a x i) p v := fun i v =>
    (congrArg (fun M : Space →L[ℝ] ℝ => M v)
      ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt).fderiv).symm
  have h0 : fderiv ℝ (fun x => curl a x 0) p = _ := ((hc 1 2).fun_sub (hc 2 1)).fderiv
  have h1 : fderiv ℝ (fun x => curl a x 1) p = _ := ((hc 2 0).fun_sub (hc 0 2)).fderiv
  have h2 : fderiv ℝ (fun x => curl a x 2) p = _ := ((hc 0 1).fun_sub (hc 1 0)).fderiv
  have e01 := congrArg (fun v : Space => v 2) (hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
  have e02 := congrArg (fun v : Space => v 1) (hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1))
  have e12 := congrArg (fun v : Space => v 0) (hsymm.eq (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1))
  rw [FieldFlow.trace_eq, Fin.sum_univ_three, hcomp, hcomp, hcomp, h0, h1, h2]
  change (fderiv ℝ (fderiv ℝ a) p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) 2
      - fderiv ℝ (fderiv ℝ a) p (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) 1)
    + (fderiv ℝ (fderiv ℝ a) p (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) 0
      - fderiv ℝ (fderiv ℝ a) p (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) 2)
    + (fderiv ℝ (fderiv ℝ a) p (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) 1
      - fderiv ℝ (fderiv ℝ a) p (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1) 0) = 0
  simp only at e01 e02 e12
  linarith

/-! ### The side wall -/

/-- The function that describes the side wall. -/
@[expose] def side (R : ℝ) (a : Space) : ℝ := R ^ 2 - (a 0 ^ 2 + a 1 ^ 2)

theorem contDiff_side (R : ℝ) : ContDiff ℝ ∞ (side R) :=
  contDiff_const.sub (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))

theorem fderiv_side (p v : Space) : fderiv ℝ (side R) p v = -(2 * (p 0 * v 0 + p 1 * v 1)) := by
  refine RopeTwist.fderiv_line ((contDiff_side R).differentiable (by simp) p) ?_
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  refine ((((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).const_sub (R ^ 2)).congr_deriv ?_
  simp
  ring

theorem mem_iff (hr : P.region = cylinder R L) {a : Space} :
    a ∈ P.region.carrier ↔ a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L := by rw [hr]; rfl

theorem held_iff (hr : P.region = cylinder R L) {a : Space} :
    a ∈ P.region.held ↔ a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ (a 2 = 0 ∨ a 2 = L) := by rw [hr]; rfl

/-- A point of the cylinder that is not on one of its ends lies on the frontier only if it lies on the side wall. -/
theorem side_eq_zero_iff (hR : 0 < R) {Q b : ℝ → ℝ} (hr : P.IsRope R L Q b) {p : Space} (hp : p ∈ P.region.carrier)
    (hh : p ∉ P.region.held) : p ∈ frontier P.region.carrier ↔ side R p = 0 := by
  have h1 := (mem_iff hr.region_eq).1 hp
  have h2 : 0 < p 2 ∧ p 2 < L := by
    refine ⟨lt_of_le_of_ne h1.2.1 fun h => hh ?_, lt_of_le_of_ne h1.2.2 fun h => hh ?_⟩
    · exact (held_iff hr.region_eq).2 ⟨h1.1, Or.inl h.symm⟩
    · exact (held_iff hr.region_eq).2 ⟨h1.1, Or.inr h⟩
  constructor
  · intro hf
    by_contra hne
    have h3 : p 0 ^ 2 + p 1 ^ 2 < R ^ 2 := lt_of_le_of_ne h1.1 fun h => hne (by rw [side, h, sub_self])
    exact hf.2 (mem_interior_iff_mem_nhds.2 (Rope.mem_nhds_carrier hr h3 h2.1 h2.2))
  · intro h0
    refine ⟨subset_closure hp, fun hi => ?_⟩
    have h3 : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := by rw [side] at h0; linarith
    have hcont : ContinuousAt (fun t : ℝ => p + t • (!₂[p 0, p 1, 0] : Space)) 0 := by fun_prop
    have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • (!₂[p 0, p 1, 0] : Space) ∈ P.region.carrier := by
      refine hcont.eventually_mem ?_
      simpa using mem_interior_iff_mem_nhds.1 hi
    obtain ⟨t, ht, ht0⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
    have h5 := ((mem_iff hr.region_eq).1 ht).1
    have h6 : (p + t • (!₂[p 0, p 1, 0] : Space)) 0 = p 0 + t * p 0 := rfl
    have h7 : (p + t • (!₂[p 0, p 1, 0] : Space)) 1 = p 1 + t * p 1 := rfl
    rw [h6, h7] at h5
    have ht1 : 0 < t := ht0
    have h8 : (p 0 + t * p 0) ^ 2 + (p 1 + t * p 1) ^ 2 = (1 + t) ^ 2 * R ^ 2 := by rw [← h3]; ring
    rw [h8] at h5
    nlinarith [pow_pos hR 2, mul_pos ht1 (pow_pos hR 2)]

end ThinRope

open ThinRope RopeTransport

/-- The side wall of the cylinder is a free wall of a rope. -/
theorem isFreeWall_side (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced) {Q b : ℝ → ℝ} (hr : P.IsRope R L Q b) :
    P.IsFreeWall fun a => R ^ 2 - (a 0 ^ 2 + a 1 ^ 2) := by
  change P.IsFreeWall (side R)
  have hc : IsCompact P.region.carrier := by
    refine Metric.isCompact_of_isClosed_isBounded hP.region_regular.isClosed ?_
    rw [hr.region_eq]
    exact isBounded_cylinder R L
  refine ⟨contDiff_side R, fun Y hY t ht p hp => ?_, fun p hp h0 => ⟨fun h => ?_, ?_⟩, fun p hp h0 => ?_⟩
  · have hm := hY.isPlasmaMap t ht
    by_cases hh : p ∈ P.region.held
    · rw [hm.held p hh]
    · have hYp : Y t p ∈ P.region.carrier := hm.bijOn.mapsTo hp
      have hYh : Y t p ∉ P.region.held := fun h => hh (by
        have h1 : Y t (Y t p) = Y t p := hm.held _ h
        rwa [hm.bijOn.injOn hYp hp h1] at h)
      rw [← side_eq_zero_iff hR hr hYp hYh, ← side_eq_zero_iff hR hr hp hh]
      exact hY.mem_frontier_iff hP.region_regular hc ht hp
  · have h1 := fderiv_side (R := R) p !₂[p 0, p 1, 0]
    rw [h] at h1
    have h2 : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := by rw [side] at h0; linarith
    have h3 : (0 : ℝ) = -(2 * (p 0 * p 0 + p 1 * p 1)) := h1
    nlinarith [pow_pos hR 2]
  · rw [fderiv_side, hr.field_eq p hp]
    simp only [ropeField, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · -- points of the side wall away from its two circles
    have h1 := (mem_iff hr.region_eq).1 hp
    have hlim : Filter.Tendsto (fun t : ℝ => p + t • (!₂[0, 0, L / 2 - p 2] : Space)) (𝓝[>] 0) (𝓝 p) := by
      have hcont : ContinuousAt (fun t : ℝ => p + t • (!₂[0, 0, L / 2 - p 2] : Space)) 0 := by fun_prop
      have h2 := hcont.tendsto
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    have h01 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [h01] with t ht
    have e0 : (p + t • (!₂[0, 0, L / 2 - p 2] : Space)) 0 = p 0 + t * 0 := rfl
    have e1 : (p + t • (!₂[0, 0, L / 2 - p 2] : Space)) 1 = p 1 + t * 0 := rfl
    have e2 : (p + t • (!₂[0, 0, L / 2 - p 2] : Space)) 2 = p 2 + t * (L / 2 - p 2) := rfl
    have h3 : 0 < p 2 + t * (L / 2 - p 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2.le) h1.2.1, mul_pos ht.1 hL]
    have h4 : p 2 + t * (L / 2 - p 2) < L := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2.le) (sub_nonneg.2 h1.2.2), mul_pos ht.1 hL]
    refine ⟨(mem_iff hr.region_eq).2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [e0, e1, mul_zero, add_zero, add_zero]; exact h1.1
    · rw [e2]; exact h3.le
    · rw [e2]; exact h4.le
    · rw [side, e0, e1, mul_zero, add_zero, add_zero]; exact h0
    · have hz : Continuous fun x : Space => x 2 := (contDiff_coord 2).continuous
      have h5 : ∀ᶠ x in 𝓝 (p + t • (!₂[0, 0, L / 2 - p 2] : Space)), x 2 ∈ Ioo 0 L :=
        hz.continuousAt.eventually_mem (Ioo_mem_nhds (by rw [e2]; exact h3) (by rw [e2]; exact h4))
      filter_upwards [h5] with x hx hx0
      refine (mem_iff hr.region_eq).2 ⟨?_, hx.1.le, hx.2.le⟩
      rw [side] at hx0
      linarith

namespace ThinRope

/-! ### Fields without tangential component on the wall -/

/-- The field vanishes on the two ends of the cylinder and has no tangential component on the side wall. -/
structure IsNormal (R L : ℝ) (a : Space → Space) : Prop where
  smooth : SmoothUpTo (cylinder R L).carrier a
  ends : ∀ p ∈ (cylinder R L).carrier, p 2 = 0 ∨ p 2 = L → a p = 0
  axial : ∀ p ∈ (cylinder R L).carrier, p 0 ^ 2 + p 1 ^ 2 = R ^ 2 → a p 2 = 0
  around : ∀ p ∈ (cylinder R L).carrier, p 0 ^ 2 + p 1 ^ 2 = R ^ 2 → p 0 * a p 1 - p 1 * a p 0 = 0

theorem mem_cylinder {a : Space} :
    a ∈ (cylinder R L).carrier ↔ a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L := Iff.rfl

theorem isCompact_cylinder (R L : ℝ) : IsCompact (cylinder R L).carrier := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_cylinder R L)
  have h0 := (contDiff_coord 0).continuous
  have h1 := (contDiff_coord 1).continuous
  have h2 := (contDiff_coord 2).continuous
  exact (isClosed_le ((h0.pow 2).add (h1.pow 2)) continuous_const).inter
    ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))

/-- The curl of such a field is tangent to the side wall. -/
theorem IsNormal.curl_tangent (hL : 0 < L) {a : Space → Space} (ha : IsNormal R L a) {p : Space}
    (hp : p ∈ (cylinder R L).carrier) (h0 : p 0 ^ 2 + p 1 ^ 2 = R ^ 2) :
    p 0 * curl a p 0 + p 1 * curl a p 1 = 0 := by
  have hd : HasFDerivAt a (fderiv ℝ a p) p := (ha.smooth.differentiableAt hp).hasFDerivAt
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun x => a x i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).comp (fderiv ℝ a p)) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd
  have hp' := mem_cylinder.1 hp
  -- the derivative around the axis of the component along the axis
  have h1 : fderiv ℝ a p !₂[-(p 1 * 1), p 0 * 1, 0] 2 = 0 := by
    have h5 : HasFDerivAt (fun x => a x 2) ((EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).comp (fderiv ℝ a p))
        (Rope.turn p 1 0 0) := by rw [Rope.turn_zero]; exact hproj 2
    have h2 : HasDerivAt (fun t => a (Rope.turn p 1 0 t) 2) (fderiv ℝ a p !₂[-(p 1 * 1), p 0 * 1, 0] 2) 0 :=
      h5.comp_hasDerivAt (0 : ℝ) (Rope.hasDerivAt_turn p 1 0)
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
    have h3 := Rope.turn_sq p 1 0 t
    have h4 : Rope.turn p 1 0 t 2 = p 2 := by rw [Rope.turn_two]; ring
    exact ha.axial _ (mem_cylinder.2 ⟨by rw [h3]; exact hp'.1, by rw [h4]; exact hp'.2.1, by rw [h4]; exact hp'.2.2⟩)
      (by rw [h3, h0])
  -- the derivative along the axis of the component around the axis
  have h2 : p 0 * fderiv ℝ a p (EuclideanSpace.single 2 1) 1 - p 1 * fderiv ℝ a p (EuclideanSpace.single 2 1) 0 = 0 := by
    have hline : HasDerivAt (fun t : ℝ => p + t • (EuclideanSpace.single 2 1 : Space)) (EuclideanSpace.single 2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 1 : Space)).const_add p
    have hi : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => a (p + t • (EuclideanSpace.single 2 1 : Space)) i)
        (fderiv ℝ a p (EuclideanSpace.single 2 1) i) 0 := fun i => by
      have h5 : HasFDerivAt (fun x => a x i) ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).comp (fderiv ℝ a p))
          (p + (0 : ℝ) • (EuclideanSpace.single 2 1 : Space)) := by rw [zero_smul, add_zero]; exact hproj i
      exact h5.comp_hasDerivAt (0 : ℝ) hline
    have h3 := ((hi 1).const_mul (p 0)).fun_sub ((hi 0).const_mul (p 1))
    have h4 : (0 : ℝ) ∈ Icc (-(p 2)) (L - p 2) := ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩
    refine ((uniqueDiffOn_Icc (by linarith : -(p 2) < L - p 2)) 0 h4).eq_deriv _ h3.hasDerivWithinAt ?_
    refine (hasDerivWithinAt_const (0 : ℝ) (Icc (-(p 2)) (L - p 2)) (0 : ℝ)).congr_of_mem (fun t ht => ?_) h4
    have e0 : (p + t • (EuclideanSpace.single 2 1 : Space)) 0 = p 0 := by simp
    have e1 : (p + t • (EuclideanSpace.single 2 1 : Space)) 1 = p 1 := by simp
    have e2 : (p + t • (EuclideanSpace.single 2 1 : Space)) 2 = p 2 + t := by simp
    have h5 := ha.around (p + t • (EuclideanSpace.single 2 1 : Space)) (mem_cylinder.2
      ⟨by rw [e0, e1]; exact hp'.1, by rw [e2]; linarith [ht.1], by rw [e2]; linarith [ht.2]⟩) (by rw [e0, e1, h0])
    rwa [e0, e1] at h5
  have h3 : (!₂[-(p 1 * 1), p 0 * 1, 0] : Space)
      = (-(p 1)) • EuclideanSpace.single 0 1 + p 0 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [h3, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  change p 0 * (fderiv ℝ a p (EuclideanSpace.single 1 1) 2 - fderiv ℝ a p (EuclideanSpace.single 2 1) 1)
    + p 1 * (fderiv ℝ a p (EuclideanSpace.single 2 1) 0 - fderiv ℝ a p (EuclideanSpace.single 0 1) 2) = 0
  linarith

/-! ### The integral of the curl over the cylinder -/

theorem norm_cross_le (u v : Space) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

/-- The three functions that describe the cylinder. -/
@[expose] def wall (R L : ℝ) : Fin 3 → Space → ℝ := ![side R, fun a => a 2, fun a => L - a 2]

theorem forall_wall {R L : ℝ} {p : ℝ → Prop} {a : Space} :
    (∀ i, p (wall R L i a)) ↔ p (side R a) ∧ p (a 2) ∧ p (L - a 2) := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    exacts [h0, h1, h2]

theorem contDiff_wall (R L : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (wall R L i) := by
  fin_cases i
  · exact contDiff_side R
  · exact contDiff_coord 2
  · exact contDiff_const.sub (contDiff_coord 2)

theorem mem_cylinder_iff_wall {p : Space} : p ∈ (cylinder R L).carrier ↔ ∀ i, 0 ≤ wall R L i p := by
  rw [forall_wall (p := fun s => 0 ≤ s), mem_cylinder, side, sub_nonneg, sub_nonneg]

theorem innerCylinder_eq : innerCylinder R L = {p | ∀ i, 0 < wall R L i p} := by
  ext p
  rw [mem_setOf_eq, forall_wall (p := fun s => 0 < s), innerCylinder, mem_setOf_eq, side, sub_pos, sub_pos]

theorem gradient_eq {g : Space → ℝ} {p u : Space} (h : ∀ v, fderiv ℝ g p v = inner ℝ u v) : ∇ g p = u := by
  rw [gradient, LinearIsometryEquiv.symm_apply_eq]
  exact ContinuousLinearMap.ext fun v => by rw [h, InnerProductSpace.toDual_apply_apply]

theorem gradient_side (p : Space) : ∇ (side R) p = !₂[-(2 * p 0), -(2 * p 1), 0] := by
  refine gradient_eq fun v => ?_
  rw [fderiv_side, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

theorem gradient_height (p : Space) : ∇ (fun a : Space => a 2) p = EuclideanSpace.single 2 1 := by
  refine gradient_eq fun v => ?_
  have h := (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).hasFDerivAt (x := p)
  rw [show fderiv ℝ (fun a : Space => a 2) p = _ from h.fderiv]
  simp [EuclideanSpace.inner_single_left]

theorem gradient_depth (p : Space) : ∇ (fun a : Space => L - a 2) p = -EuclideanSpace.single 2 1 := by
  refine gradient_eq fun v => ?_
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).hasFDerivAt (x := p)).const_sub L
  rw [show fderiv ℝ (fun a : Space => L - a 2) p = _ from h.fderiv]
  simp [EuclideanSpace.inner_single_left]

/-- Near the wall the tangential component is at most a multiple of the function that describes the wall. -/
theorem IsNormal.exists_bound (hR : 0 < R) (hL : 0 < L) {a : Space → Space} (ha : IsNormal R L a) :
    ∃ C, ∀ i, ∀ p ∈ (cylinder R L).carrier, ‖cross (∇ (wall R L i) p) (a p)‖ ≤ C * wall R L i p := by
  obtain ⟨M, hM⟩ := (isCompact_cylinder R L).exists_bound_of_continuousOn ha.smooth.continuousOn_fderiv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_cylinder.2 ⟨by simp; positivity, le_rfl, hL.le⟩))
  have hlip : ∀ p ∈ (cylinder R L).carrier, ∀ p' ∈ (cylinder R L).carrier, ‖a p - a p'‖ ≤ M * ‖p - p'‖ :=
    fun p hp p' hp' => (convex_cylinder R L).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => ha.smooth.differentiableAt hx) hM hp' hp
  have hsingle : ‖(EuclideanSpace.single 2 1 : Space)‖ = 1 := by simp
  -- the two ends
  have hend : ∀ p ∈ (cylinder R L).carrier, ∀ s, s = 0 ∨ s = L → ‖a p‖ ≤ M * |p 2 - s| := by
    intro p hp s hs
    have hp1 := mem_cylinder.1 hp
    have hp' : (!₂[p 0, p 1, s] : Space) ∈ (cylinder R L).carrier :=
      mem_cylinder.2 ⟨hp1.1, by rcases hs with h | h <;> simp [h, hL.le], by rcases hs with h | h <;> simp [h, hL.le]⟩
    have h1 := hlip p hp _ hp'
    rw [ha.ends _ hp' hs, sub_zero] at h1
    have h2 : p - !₂[p 0, p 1, s] = (p 2 - s) • (EuclideanSpace.single 2 1 : Space) := by
      ext i
      fin_cases i <;> simp
    rwa [h2, norm_smul, hsingle, mul_one, Real.norm_eq_abs] at h1
  refine ⟨2 * M, fun i p hp => ?_⟩
  have hp1 := mem_cylinder.1 hp
  fin_cases i
  · -- the side wall: compare with the point of the wall on the same radius
    change ‖cross (∇ (side R) p) (a p)‖ ≤ 2 * M * side R p
    rw [gradient_side]
    set r := axisDist p with hr
    have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Rope.axisDist_sq p
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrR : r ≤ R := (Rope.axisDist_mem hR hp1.1).2
    have hgn : ‖(!₂[-(2 * p 0), -(2 * p 1), 0] : Space)‖ = 2 * r := by
      rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (by positivity : 0 ≤ 2 * r), ← sq_eq_sq_iff_abs_eq_abs,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [mul_pow, sq_abs]
      linear_combination (-4 : ℝ) * hr2
    rcases hr0.eq_or_lt with h0 | h0
    · have h1 := norm_cross_le !₂[-(2 * p 0), -(2 * p 1), 0] (a p)
      rw [hgn, ← h0, mul_zero, zero_mul] at h1
      refine h1.trans ?_
      have : 0 ≤ side R p := by rw [side]; linarith [hp1.1]
      positivity
    · let p' : Space := !₂[R / r * p 0, R / r * p 1, p 2]
      have h3 : (R / r * p 0) ^ 2 + (R / r * p 1) ^ 2 = R ^ 2 := by
        have h4 : (R / r * p 0) ^ 2 + (R / r * p 1) ^ 2 = (R / r) ^ 2 * r ^ 2 := by rw [hr2]; ring
        rw [h4]; field_simp
      have hp' : p' ∈ (cylinder R L).carrier := mem_cylinder.2 ⟨h3.le, hp1.2.1, hp1.2.2⟩
      have h5 : a p' 2 = 0 := ha.axial p' hp' h3
      have h6 : p 0 * a p' 1 - p 1 * a p' 0 = 0 := by
        have h7 : R / r * p 0 * a p' 1 - R / r * p 1 * a p' 0 = 0 := ha.around p' hp' h3
        have h8 : R / r * (p 0 * a p' 1 - p 1 * a p' 0) = 0 := by linarith
        exact (mul_eq_zero.1 h8).resolve_left (by positivity)
      have h7 : cross !₂[-(2 * p 0), -(2 * p 1), 0] (a p) = cross !₂[-(2 * p 0), -(2 * p 1), 0] (a p - a p') := by
        ext i
        fin_cases i
        · simp [cross, h5]
        · simp [cross, h5]
        · simp [cross]; linear_combination (-2 : ℝ) * h6
      have h8 : ‖p - p'‖ = R - r := by
        have h9 : p - p' = (1 - R / r) • (!₂[p 0, p 1, 0] : Space) := by
          ext i
          fin_cases i
          · simp [p']; ring
          · simp [p']; ring
          · simp [p']
        have h10 : ‖(!₂[p 0, p 1, 0] : Space)‖ = r := by
          rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hr0, ← sq_eq_sq_iff_abs_eq_abs,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp
          exact hr2.symm
        have h11 : 1 ≤ R / r := (one_le_div h0).2 hrR
        rw [h9, norm_smul, h10, Real.norm_of_nonpos (by linarith)]
        field_simp
        ring
      rw [h7]
      refine (norm_cross_le _ _).trans ?_
      rw [hgn]
      have h9 := hlip p hp p' hp'
      rw [h8] at h9
      calc 2 * r * ‖a p - a p'‖ ≤ 2 * r * (M * (R - r)) := mul_le_mul_of_nonneg_left h9 (by positivity)
        _ ≤ 2 * M * side R p := by
          rw [side, ← hr2]
          have h10 : 0 ≤ M * R * (R - r) := mul_nonneg (mul_nonneg hM0 hR.le) (sub_nonneg.2 hrR)
          nlinarith
  · change ‖cross (∇ (fun a : Space => a 2) p) (a p)‖ ≤ 2 * M * p 2
    rw [gradient_height]
    refine (norm_cross_le _ _).trans ?_
    have h1 := hend p hp 0 (Or.inl rfl)
    rw [sub_zero, abs_of_nonneg hp1.2.1] at h1
    rw [hsingle, one_mul]
    nlinarith [mul_nonneg hM0 hp1.2.1]
  · change ‖cross (∇ (fun a : Space => L - a 2) p) (a p)‖ ≤ 2 * M * (L - p 2)
    rw [gradient_depth]
    refine (norm_cross_le _ _).trans ?_
    have h1 := hend p hp L (Or.inr rfl)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hp1.2.2)] at h1
    rw [norm_neg, hsingle, one_mul]
    nlinarith [mul_nonneg hM0 (sub_nonneg.2 hp1.2.2)]

/-- The part of the wall where one of the three functions vanishes has volume zero. -/
theorem volume_wall_eq_zero (hR : 0 < R) (hL : 0 < L) (hv : volume (frontier (cylinder R L).carrier) = 0) (i : Fin 3) :
    volume {p | p ∈ (cylinder R L).carrier ∧ wall R L i p = 0} = 0 := by
  refine measure_mono_null (fun p hp => ?_) hv
  obtain ⟨hp, h0⟩ := hp
  refine ⟨subset_closure hp, fun hi => ?_⟩
  -- the function would be nonnegative near a zero, so its derivative would vanish there
  have h1 : IsLocalMin (wall R L i) p := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hi] with x hx
    rw [h0]
    exact mem_cylinder_iff_wall.1 hx i
  have h2 : ∇ (wall R L i) p = 0 := by
    rw [gradient, h1.fderiv_eq_zero, map_zero]
  have hsingle : (EuclideanSpace.single 2 1 : Space) ≠ 0 := by simp
  fin_cases i
  · have h3 : ∇ (side R) p = 0 := h2
    have h4 : side R p = 0 := h0
    rw [gradient_side] at h3
    have h5 : -(2 * p 0) = 0 := congrArg (fun v : Space => v 0) h3
    have h6 : -(2 * p 1) = 0 := congrArg (fun v : Space => v 1) h3
    have h7 : p 0 = 0 := by linarith
    have h8 : p 1 = 0 := by linarith
    rw [side, h7, h8] at h4
    have := pow_pos hR 2
    norm_num at h4
    exact hR.ne' h4
  · exact hsingle ((gradient_height p).symm.trans h2)
  · exact hsingle (neg_eq_zero.1 ((gradient_depth (L := L) p).symm.trans h2))

theorem ae_eq_inner (hR : 0 < R) (hL : 0 < L) (hv : volume (frontier (cylinder R L).carrier) = 0) :
    innerCylinder R L =ᵐ[volume] (cylinder R L).carrier := by
  refine Filter.EventuallyLE.antisymm (Filter.Eventually.of_forall fun p hp => ?_) ?_
  · exact mem_cylinder.2 ⟨(show p ∈ innerCylinder R L from hp).1.le, (show p ∈ innerCylinder R L from hp).2.1.le,
      (show p ∈ innerCylinder R L from hp).2.2.le⟩
  · refine (ae_le_set (s := (cylinder R L).carrier) (t := innerCylinder R L)).2 ?_
    refine measure_mono_null (t := ⋃ i, {p | p ∈ (cylinder R L).carrier ∧ wall R L i p = 0}) (fun p hp => ?_)
      (measure_iUnion_null fun i => volume_wall_eq_zero hR hL hv i)
    have h1 := hp.2
    rw [innerCylinder_eq, mem_setOf_eq, not_forall] at h1
    obtain ⟨i, hi⟩ := h1
    exact mem_iUnion.2 ⟨i, hp.1, le_antisymm (not_lt.1 hi) (mem_cylinder_iff_wall.1 hp.1 i)⟩

/-- The curl is symmetric for the integral over the cylinder, if one of the fields has no tangential component. -/
theorem IsNormal.integral_curl_comm (hR : 0 < R) (hL : 0 < L) (hv : volume (frontier (cylinder R L).carrier) = 0)
    {a c : Space → Space} (ha : IsNormal R L a) (hc : ContDiffOn ℝ 1 c (innerCylinder R L))
    (hb : ∃ M, ∀ p ∈ innerCylinder R L, ‖c p‖ ≤ M ∧ ‖curl c p‖ ≤ M) :
    ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (c p) = ∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl c p) := by
  rw [innerCylinder_eq] at hc hb
  exact integral_inner_curl_comm (isCompact_cylinder R L) (fun i => (contDiff_wall R L i).of_le (by simp))
    (fun p => mem_cylinder_iff_wall) (volume_wall_eq_zero hR hL hv) ha.smooth hc hb (ha.exists_bound hR hL)

end ThinRope

/-- **Proposition 15.** Let the field of Gold and Hoyle with `B_c > 0` fill a rigid cylinder of radius `R > 0` and length
`L > 0`, and let the forces balance. Let `ε = |q| R`, `K = (1 + ε²)^(1/2)` and `θ = q L`. If
`2 π ε + 2 ε² K³ (K |θ| + 2 ε) ≤ 1`, equation (44), no ideal motion of any size can release magnetic energy. -/
theorem thinRope_magneticEnergy_le (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc) (hP : P.IsBalanced)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {ε K : ℝ} (hε : ε = |q| * R) (hK : K = √(1 + ε ^ 2))
    (hthin : 2 * Real.pi * ε + 2 * ε ^ 2 * K ^ 3 * (K * |q * L| + 2 * ε) ≤ 1) {X : Space → Space}
    (hX : P.region.IsAdmissible X) : P.magneticEnergy id ≤ P.magneticEnergy X := by
  have hreg := hr.region_eq
  have hper : P.region.periods = ⊥ := by rw [hreg]; rfl
  have hcell : P.region.cell = (cylinder R L).carrier := by rw [hreg]; rfl
  have hcar : P.region.carrier = (cylinder R L).carrier := by rw [hreg]
  have hbdd : Bornology.IsBounded P.region.cell := by rw [hcell]; exact isBounded_cylinder R L
  have hc : IsCompact P.region.carrier := by rw [hcar]; exact isCompact_cylinder R L
  have hv : volume (frontier (cylinder R L).carrier) = 0 := by rw [← hcar]; exact hP.region_regular.volume_frontier
  have hmeas : MeasurableSet (cylinder R L).carrier := (isCompact_cylinder R L).isClosed.measurableSet
  have hint : ∀ {f : Space → ℝ}, ContinuousOn f (cylinder R L).carrier → IntegrableOn f (cylinder R L).carrier :=
    fun hf => hf.integrableOn_compact (isCompact_cylinder R L)
  -- the vector potential of the field
  have hA := contDiff_ropePotential Bc q
  have hAB : ∀ p ∈ P.region.carrier, curl (ropePotential Bc q) p = P.field p := fun p hp => by
    rw [curl_ropePotential, hr.field_eq p hp]
  -- the vector potential of the change of the field
  obtain ⟨a, hasm, hfroz, hheld, hfree, hhel⟩ := exists_frozen_potential hP hper hc hA hAB hX
  have hfw := isFreeWall_side hR hL hP hr
  have hnorm : IsNormal R L a := by
    have hside : ∀ p ∈ (cylinder R L).carrier, p 0 ^ 2 + p 1 ^ 2 = R ^ 2 → ∀ v : Space, p 0 * v 0 + p 1 * v 1 = 0 →
        inner ℝ (a p) v = 0 := by
      intro p hp h0 v hv
      refine hfree _ hfw p (by rw [hcar]; exact hp) (by rw [h0, sub_self]) v ?_
      change fderiv ℝ (side R) p v = 0
      rw [fderiv_side, hv]; ring
    refine ⟨by rw [← hcar]; exact hasm, fun p hp h => ?_, fun p hp h0 => ?_, fun p hp h0 => ?_⟩
    · exact hheld p ((held_iff hreg).2 ⟨(mem_cylinder.1 hp).1, h⟩)
    · have h1 := hside p hp h0 (EuclideanSpace.single 2 1) (by simp)
      simpa [EuclideanSpace.inner_single_right] using h1
    · have h1 := hside p hp h0 !₂[-(p 1), p 0, 0] (by simp; ring)
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp at h1
      linarith
  have hbs : SmoothUpTo (cylinder R L).carrier (curl a) := smoothUpTo_curl hnorm.smooth
  -- a field whose curl is the change of the field, with a small norm
  obtain ⟨c, hc1, hcurl, ⟨M, hM⟩, hcE⟩ := exists_chord_potential hR (isCompact_cylinder R L) hbs
    (fun p hp => trace_curl hnorm.smooth hp) fun p hp h0 => hnorm.curl_tangent hL hp h0
  obtain ⟨Mb, hMb⟩ := (isCompact_cylinder R L).exists_bound_of_continuousOn hbs.continuousOn
  have hinner : innerCylinder R L ⊆ (cylinder R L).carrier := fun p hp => mem_cylinder.2 ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hae := ae_eq_inner hR hL hv
  have hopen : IsOpen (innerCylinder R L) := Rope.isOpen_inside R L
  have hfield : ContinuousOn P.field (cylinder R L).carrier := by rw [← hcar]; exact hP.smooth_field.continuousOn
  have hAc : ContinuousOn (ropePotential Bc q) (cylinder R L).carrier := hA.continuous.continuousOn
  have hac := hnorm.smooth.continuousOn
  have hbc := hbs.continuousOn
  -- the two integrals of the helicity
  have h1 : ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (c p)
      = ∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p) := by
    rw [hnorm.integral_curl_comm hR hL hv hc1 ⟨max M Mb, fun p hp => ⟨(hM p hp).trans (le_max_left _ _), by
      rw [hcurl p hp]; exact (hMb p (hinner hp)).trans (le_max_right _ _)⟩⟩]
    rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
    exact setIntegral_congr_fun hopen.measurableSet fun p hp => by simp only [hcurl p hp]
  have h2 : ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (ropePotential Bc q p)
      = ∫ p in (cylinder R L).carrier, inner ℝ (a p) (P.field p) := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_cylinder R L).exists_bound_of_continuousOn hAc
    obtain ⟨M₂, hM₂⟩ := (isCompact_cylinder R L).exists_bound_of_continuousOn hfield
    rw [hnorm.integral_curl_comm hR hL hv (hA.contDiffOn.of_le (by simp)) ⟨max M₁ M₂, fun p hp =>
      ⟨(hM₁ p (hinner hp)).trans (le_max_left _ _), by
        rw [hAB p (by rw [hcar]; exact hinner hp)]; exact (hM₂ p (hinner hp)).trans (le_max_right _ _)⟩⟩]
    exact setIntegral_congr_fun hmeas fun p hp => by simp only [hAB p (by rw [hcar]; exact hp)]
  have hin : ∀ {f g : Space → Space}, ContinuousOn f (cylinder R L).carrier → ContinuousOn g (cylinder R L).carrier →
      ContinuousOn (fun p => inner ℝ (f p) (g p)) (cylinder R L).carrier := fun hf hg => hf.inner hg
  have iaB := hint (hin hac hfield)
  have iab := hint (hin hac hbc)
  have iAb := hint (hin hbc hAc)
  have iBb := hint (hin hfield hbc)
  have ibb : IntegrableOn (fun p => ‖curl a p‖ ^ 2) (cylinder R L).carrier := hint (hbc.norm.pow 2)
  have h3 : 2 * ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (ropePotential Bc q p)
      = -∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p) := by
    rw [hcar] at hhel
    have h4 : ∫ p in (cylinder R L).carrier, inner ℝ (a p) (P.field p + curl a p)
        = (∫ p in (cylinder R L).carrier, inner ℝ (a p) (P.field p))
          + ∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p) := by
      rw [← integral_add iaB iab]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => inner_add_right _ _ _)
    have h5 : ∫ p in (cylinder R L).carrier, inner ℝ (ropePotential Bc q p) (curl a p)
        = ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (ropePotential Bc q p) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => real_inner_comm _ _)
    rw [h4, h5, ← h2] at hhel
    linarith
  -- the bound of the helicity of the change
  set E := ∫ p in (cylinder R L).carrier, ‖curl a p‖ ^ 2 with hE
  have hE0 : 0 ≤ E := integral_nonneg fun p => sq_nonneg _
  have h4 : |∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p)| ≤ 2 * R * E := by
    rw [← h1]
    rw [setIntegral_congr_set hae] at hcE
    have hfin : volume (innerCylinder R L) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hinner) (isCompact_cylinder R L).measure_lt_top).ne
    have icc : IntegrableOn (fun p => ‖c p‖ ^ 2) (cylinder R L).carrier := by
      refine IntegrableOn.congr_set_ae ?_ hae.symm
      have hcc : ContinuousOn (fun p => ‖c p‖ ^ 2) (innerCylinder R L) := hc1.continuousOn.norm.pow 2
      refine IntegrableOn.of_bound (lt_top_iff_ne_top.2 hfin) (hcc.aestronglyMeasurable hopen.measurableSet) (M ^ 2) ?_
      refine (ae_restrict_iff' hopen.measurableSet).2 (Filter.Eventually.of_forall fun p hp => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM p hp) 2
    have h5 : |∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (c p)|
        ≤ ∫ p in (cylinder R L).carrier, (R * ‖curl a p‖ ^ 2 + (4 * R)⁻¹ * ‖c p‖ ^ 2) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((ibb.const_mul _).add (icc.const_mul _))
        (Filter.Eventually.of_forall fun p => ?_)
      refine (norm_inner_le_norm _ _).trans ?_
      have h6 : R * ‖curl a p‖ ^ 2 + (4 * R)⁻¹ * ‖c p‖ ^ 2 - ‖curl a p‖ * ‖c p‖
          = (4 * R)⁻¹ * (2 * R * ‖curl a p‖ - ‖c p‖) ^ 2 := by
        field_simp
        ring
      have h7 : 0 ≤ (4 * R)⁻¹ * (2 * R * ‖curl a p‖ - ‖c p‖) ^ 2 := by positivity
      linarith
    rw [integral_add (ibb.const_mul _) (icc.const_mul _), integral_const_mul, integral_const_mul] at h5
    refine h5.trans ?_
    have h6 : (4 * R)⁻¹ * ∫ p in (cylinder R L).carrier, ‖c p‖ ^ 2 ≤ (4 * R)⁻¹ * ((2 * R) ^ 2 * E) :=
      mul_le_mul_of_nonneg_left hcE (by positivity)
    have h7 : (4 * R)⁻¹ * ((2 * R) ^ 2 * E) = R * E := by
      field_simp
      ring
    rw [h7] at h6
    linarith
  -- the term of second order
  have h5 := abs_integral_le_of_isRope hR hL hB hP hr hε hK hX (b := curl a) (by rw [hcar]; exact hbc) hfroz
  rw [hcar, ← hE] at h5
  have h6 : ∫ p in (cylinder R L).carrier, inner ℝ (P.field p - (2 * q) • ropePotential Bc q p) (curl a p)
      = (∫ p in (cylinder R L).carrier, inner ℝ (P.field p) (curl a p))
        - 2 * q * ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (ropePotential Bc q p) := by
    rw [← integral_const_mul, ← integral_sub iBb (iAb.const_mul (2 * q))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [inner_sub_left, inner_smul_left, real_inner_comm (curl a p) (ropePotential Bc q p), conj_trivial]
  -- the two energies
  have h7 : P.magneticEnergy X = ∫ p in (cylinder R L).carrier, ‖P.field p + curl a p‖ ^ 2 / 2 := by
    have h8 := hP.magneticEnergy_eq hbdd hper hX.1 (B := fun p => P.field p + curl a p)
      (by rw [hcar]; exact hfield.add hbc) hfroz
    rwa [hcar] at h8
  have h8 : P.magneticEnergy id = ∫ p in (cylinder R L).carrier, ‖P.field p‖ ^ 2 / 2 := by
    have h9 := hP.magneticEnergy_eq hbdd hper P.region.isPlasmaMap_id (B := P.field)
      (by rw [hcar]; exact hfield) fun p _ => by
        rw [fderiv_id]
        have h10 : (ContinuousLinearMap.id ℝ Space).det = 1 := by
          rw [ContinuousLinearMap.det]; exact LinearMap.det_id
        rw [h10, one_smul]; rfl
    rwa [hcar] at h9
  have iBB : IntegrableOn (fun p => ‖P.field p‖ ^ 2 / 2) (cylinder R L).carrier :=
    hint ((hfield.norm.pow 2).div_const 2)
  have h9 : P.magneticEnergy X = P.magneticEnergy id
      + ((∫ p in (cylinder R L).carrier, inner ℝ (P.field p) (curl a p)) + E / 2) := by
    have i1 : IntegrableOn (fun p => inner ℝ (P.field p) (curl a p) + ‖curl a p‖ ^ 2 / 2) (cylinder R L).carrier :=
      iBb.add (ibb.div_const 2)
    rw [h7, h8, hE, ← integral_div, ← integral_add iBb (ibb.div_const 2), ← integral_add iBB i1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [norm_add_sq_real]
    ring
  rw [h9]
  -- the arithmetic
  have h10 : 2 ≤ Real.pi := Real.two_le_pi
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h11 : |q| * |∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p)| ≤ Real.pi * ε * E := by
    calc |q| * |∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p)| ≤ |q| * (2 * R * E) :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg q)
      _ = 2 * ε * E := by rw [hε]; ring
      _ ≤ Real.pi * ε * E := by gcongr
  rw [← abs_mul] at h11
  have h12 := (abs_le.1 h11).2
  have h16 : |2 * ∫ p in (cylinder R L).carrier, inner ℝ (P.field p - (2 * q) • ropePotential Bc q p) (curl a p)|
      ≤ 2 * ε ^ 2 * K ^ 3 * (K * |q * L| + 2 * ε) * E := by
    rw [abs_mul, abs_two]
    exact h5
  have h13 := (abs_le.1 h16).1
  rw [h6] at h13
  have h14 := mul_le_mul_of_nonneg_right hthin hE0
  have h15 : 2 * q * (2 * ∫ p in (cylinder R L).carrier, inner ℝ (curl a p) (ropePotential Bc q p))
      = 2 * q * -∫ p in (cylinder R L).carrier, inner ℝ (a p) (curl a p) := by rw [h3]
  linarith

end PlasmaEnergy
