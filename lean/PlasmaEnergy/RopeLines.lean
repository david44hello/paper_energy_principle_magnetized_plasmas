-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FieldLines
public import PlasmaEnergy.Defs

public section

/-!
# The cylinder and the field lines of a rope
-/

open scoped ContDiff Topology
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {R L : ℝ} {Q b : ℝ → ℝ}

/-- The helix that starts at the point `(r cos θ₀, r sin θ₀, 0)`, turns with the angular velocity `κ` and rises with the
velocity `v`. -/
@[expose] noncomputable def helix (r θ₀ κ v t : ℝ) : Space :=
  !₂[r * Real.cos (θ₀ + κ * t), r * Real.sin (θ₀ + κ * t), v * t]

private theorem space_norm_sq_coordinates (a : Space) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private theorem radius_sq_le {r R : ℝ} (hr : r ∈ Icc 0 R) :
    r ^ 2 ≤ R ^ 2 := by
  have hp : 0 ≤ (R - r) * (R + r) :=
    mul_nonneg (sub_nonneg.mpr hr.2) (by linarith [hr.1, hr.2])
  nlinarith

private theorem helix_radius_sq (r θ₀ κ v t : ℝ) :
    (helix r θ₀ κ v t) 0 ^ 2 + (helix r θ₀ κ v t) 1 ^ 2 = r ^ 2 := by
  change (r * Real.cos (θ₀ + κ * t)) ^ 2 +
    (r * Real.sin (θ₀ + κ * t)) ^ 2 = r ^ 2
  calc
    _ = r ^ 2 * (Real.sin (θ₀ + κ * t) ^ 2 +
        Real.cos (θ₀ + κ * t) ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem axisDist_helix (r θ₀ κ v t : ℝ) (hr : 0 ≤ r) :
    axisDist (helix r θ₀ κ v t) = r := by
  unfold axisDist
  rw [helix_radius_sq, Real.sqrt_sq hr]

private theorem hasDerivAt_helix (r θ₀ κ v t : ℝ) :
    HasDerivAt (helix r θ₀ κ v)
      !₂[-(r * κ * Real.sin (θ₀ + κ * t)),
        r * κ * Real.cos (θ₀ + κ * t), v] t := by
  let e₀ : Space := !₂[1, 0, 0]
  let e₁ : Space := !₂[0, 1, 0]
  let e₂ : Space := !₂[0, 0, 1]
  have hangle : HasDerivAt (fun s : ℝ => θ₀ + κ * s) κ t := by
    simpa using ((hasDerivAt_id t).const_mul κ).const_add θ₀
  have h :=
    (((hangle.cos.const_mul r).smul_const e₀).add
      ((hangle.sin.const_mul r).smul_const e₁)).add
      (((hasDerivAt_id t).const_mul v).smul_const e₂)
  convert h using 1
  · funext s
    ext i
    fin_cases i <;> simp [helix, e₀, e₁, e₂]
  · ext i
    fin_cases i <;> simp [e₀, e₁, e₂] <;> ring

private theorem hasDerivAt_rope_helix (Q b : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ t : ℝ) :
    HasDerivAt (helix r θ₀ (Q r * b r) (b r))
      (ropeField Q b (helix r θ₀ (Q r * b r) (b r) t)) t := by
  have haxis := axisDist_helix r θ₀ (Q r * b r) (b r) t hr
  convert hasDerivAt_helix r θ₀ (Q r * b r) (b r) t using 1
  simp only [ropeField, haxis]
  ext i
  fin_cases i <;> simp [helix] <;> ring

private theorem helix_mem_cylinder {R L r θ₀ κ v t : ℝ}
    (hr : r ∈ Icc 0 R) (hv : 0 < v) (ht : t ∈ Icc 0 (L / v)) :
    helix r θ₀ κ v t ∈ (cylinder R L).carrier := by
  change (helix r θ₀ κ v t) 0 ^ 2 + (helix r θ₀ κ v t) 1 ^ 2 ≤ R ^ 2 ∧
    0 ≤ (helix r θ₀ κ v t) 2 ∧ (helix r θ₀ κ v t) 2 ≤ L
  refine ⟨?_, ?_, ?_⟩
  · rw [helix_radius_sq]
    exact radius_sq_le hr
  · change 0 ≤ v * t
    exact mul_nonneg hv.le ht.1
  · change v * t ≤ L
    have h := (le_div_iff₀ hv).mp ht.2
    nlinarith

theorem isBounded_cylinder (R L : ℝ) : Bornology.IsBounded (cylinder R L).carrier := by
  refine (isCompact_closedBall (0 : Space) (|R| + |L|)).isBounded.subset ?_
  intro a ha
  change a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L at ha
  have hL : 0 ≤ L := le_trans ha.2.1 ha.2.2
  have hz : a 2 ^ 2 ≤ L ^ 2 := by
    have hp : 0 ≤ (L - a 2) * (L + a 2) :=
      mul_nonneg (sub_nonneg.mpr ha.2.2) (add_nonneg hL ha.2.1)
    nlinarith
  have hn : ‖a‖ ^ 2 ≤ R ^ 2 + L ^ 2 := by
    rw [space_norm_sq_coordinates]
    linarith [ha.1, hz]
  have hbound : ‖a‖ ≤ |R| + |L| := by
    by_contra h
    have hlt : |R| + |L| < ‖a‖ := lt_of_not_ge h
    have hp : 0 < (‖a‖ - (|R| + |L|)) * (‖a‖ + (|R| + |L|)) :=
      mul_pos (sub_pos.mpr hlt) (by
        linarith [norm_nonneg a, abs_nonneg R, abs_nonneg L])
    nlinarith [sq_abs R, sq_abs L, mul_nonneg (abs_nonneg R) (abs_nonneg L)]
  simpa only [Metric.mem_closedBall, dist_zero_right] using hbound

theorem convex_cylinder (R L : ℝ) : Convex ℝ (cylinder R L).carrier := by
  intro a ha a' ha' s t hs ht hst
  change a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L at ha
  change a' 0 ^ 2 + a' 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a' 2 ∧ a' 2 ≤ L at ha'
  change (s * a 0 + t * a' 0) ^ 2 + (s * a 1 + t * a' 1) ^ 2 ≤ R ^ 2 ∧
    0 ≤ s * a 2 + t * a' 2 ∧ s * a 2 + t * a' 2 ≤ L
  have hsq (u v : ℝ) : (s * u + t * v) ^ 2 ≤ s * u ^ 2 + t * v ^ 2 := by
    have ht' : t = 1 - s := by linarith
    rw [ht']
    have hp : 0 ≤ s * (1 - s) * (u - v) ^ 2 :=
      mul_nonneg (mul_nonneg hs (by linarith)) (sq_nonneg (u - v))
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc
      (s * a 0 + t * a' 0) ^ 2 + (s * a 1 + t * a' 1) ^ 2
          ≤ s * (a 0 ^ 2 + a 1 ^ 2) + t * (a' 0 ^ 2 + a' 1 ^ 2) := by
            nlinarith [hsq (a 0) (a' 0), hsq (a 1) (a' 1)]
      _ ≤ s * R ^ 2 + t * R ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ha.1 hs)
          (mul_le_mul_of_nonneg_left ha'.1 ht)
      _ = R ^ 2 := by rw [← add_mul, hst, one_mul]
  · exact add_nonneg (mul_nonneg hs ha.2.1) (mul_nonneg ht ha'.2.1)
  · calc
      s * a 2 + t * a' 2 ≤ s * L + t * L :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2.2 hs)
          (mul_le_mul_of_nonneg_left ha'.2.2 ht)
      _ = L := by rw [← add_mul, hst, one_mul]

private theorem exists_polar_coordinates (a : Space) :
    ∃ θ : ℝ, a 0 = axisDist a * Real.cos θ ∧
      a 1 = axisDist a * Real.sin θ := by
  let z : ℂ := ⟨a 0, a 1⟩
  have hnorm : ‖z‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    simpa [z, pow_two] using (RCLike.norm_sq_eq_def (z := z))
  have hradius : axisDist a ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    unfold axisDist
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hradius_nonneg : 0 ≤ axisDist a := Real.sqrt_nonneg _
  have hz : ‖z‖ = axisDist a := by
    nlinarith [norm_nonneg z]
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [← hz]
    exact (Complex.norm_mul_cos_arg z).symm
  · rw [← hz]
    exact (Complex.norm_mul_sin_arg z).symm

/-- The wall of a cylinder is smooth except at the two circles at its ends. -/
theorem hasPiecewiseSmoothWall_cylinder (hR : 0 < R) (hL : 0 < L) : HasPiecewiseSmoothWall (cylinder R L).carrier := by
  let e : Fin 3 → Space →L[ℝ] ℝ :=
    fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  have hcoord (i : Fin 3) : ContDiff ℝ 1 (fun a : Space => a i) :=
    (e i).contDiff
  have hrad : ContDiff ℝ 1 (fun a : Space => a 0 ^ 2 + a 1 ^ 2) :=
    ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
  have hclosed : IsClosed (cylinder R L).carrier := by
    exact (isClosed_le hrad.continuous continuous_const).inter
      ((isClosed_le continuous_const (hcoord 2).continuous).inter
        (isClosed_le (hcoord 2).continuous continuous_const))
  let edge : ℕ → ℝ → Space :=
    fun k s => !₂[R * Real.cos s, R * Real.sin s, if k = 0 then 0 else L]
  refine ⟨edge, ?_, ?_⟩
  · intro k
    apply contDiff_euclidean.2
    intro i
    fin_cases i
    · change ContDiff ℝ 1 (fun s : ℝ => R * Real.cos s)
      fun_prop
    · change ContDiff ℝ 1 (fun s : ℝ => R * Real.sin s)
      fun_prop
    · change ContDiff ℝ 1 (fun _ : ℝ => if k = 0 then (0 : ℝ) else L)
      exact contDiff_const
  · intro p hp
    have hpD : p ∈ (cylinder R L).carrier := by
      have hmem := frontier_subset_closure hp
      rwa [hclosed.closure_eq] at hmem
    change p 0 ^ 2 + p 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ L at hpD
    have nearRad (h : p 0 ^ 2 + p 1 ^ 2 < R ^ 2) :
        ∀ᶠ a : Space in 𝓝 p, a 0 ^ 2 + a 1 ^ 2 < R ^ 2 :=
      (isOpen_lt hrad.continuous continuous_const).mem_nhds h
    have nearBot (h : 0 < p 2) :
        ∀ᶠ a : Space in 𝓝 p, 0 < a 2 :=
      (isOpen_lt continuous_const (hcoord 2).continuous).mem_nhds h
    have nearTop (h : p 2 < L) :
        ∀ᶠ a : Space in 𝓝 p, a 2 < L :=
      (isOpen_lt (hcoord 2).continuous continuous_const).mem_nhds h
    have strictBot (h : p 2 ≠ 0) : 0 < p 2 := by
      by_contra hn
      exact h (le_antisymm (le_of_not_gt hn) hpD.2.1)
    have strictTop (h : p 2 ≠ L) : p 2 < L := by
      by_contra hn
      exact h (le_antisymm hpD.2.2 (le_of_not_gt hn))
    have onEdge (hside : p 0 ^ 2 + p 1 ^ 2 = R ^ 2)
        (hz : p 2 = 0 ∨ p 2 = L) :
        ∃ k, p ∈ range (edge k) := by
      have haxis : axisDist p = R := by
        unfold axisDist
        rw [hside, Real.sqrt_sq hR.le]
      obtain ⟨θ, hθ0, hθ1⟩ := exists_polar_coordinates p
      rw [haxis] at hθ0 hθ1
      rcases hz with hz | hz
      · refine ⟨0, θ, ?_⟩
        ext i
        fin_cases i
        · change R * Real.cos θ = p 0
          exact hθ0.symm
        · change R * Real.sin θ = p 1
          exact hθ1.symm
        · change (0 : ℝ) = p 2
          exact hz.symm
      · refine ⟨1, θ, ?_⟩
        ext i
        fin_cases i
        · change R * Real.cos θ = p 0
          exact hθ0.symm
        · change R * Real.sin θ = p 1
          exact hθ1.symm
        · change L = p 2
          exact hz.symm
    by_cases hside : p 0 ^ 2 + p 1 ^ 2 = R ^ 2
    · by_cases hp0 : p 2 = 0
      · exact Or.inr (onEdge hside (Or.inl hp0))
      · by_cases hpL : p 2 = L
        · exact Or.inr (onEdge hside (Or.inr hpL))
        · apply Or.inl
          refine ⟨fun a : Space => a 0 ^ 2 + a 1 ^ 2 - R ^ 2, ?_, ?_, ?_, ?_⟩
          · exact (hrad.sub contDiff_const).contDiffAt
          · exact sub_eq_zero.mpr hside
          · have hd :
                HasFDerivAt (fun a : Space => a 0 ^ 2 + a 1 ^ 2 - R ^ 2)
                  ((2 * p 0) • e 0 + (2 * p 1) • e 1) p := by
              have hd0 : HasFDerivAt (fun a : Space => a 0) (e 0) p :=
                (e 0).hasFDerivAt
              have hd1 : HasFDerivAt (fun a : Space => a 1) (e 1) p :=
                (e 1).hasFDerivAt
              simpa [smul_smul, two_smul, two_mul, add_smul] using
                ((hd0.pow 2).add (hd1.pow 2)).sub_const (R ^ 2)
            rw [hd.fderiv]
            intro hzero
            have he := congrArg (fun f : Space →L[ℝ] ℝ => f p) hzero
            change (2 * p 0) * p 0 + (2 * p 1) * p 1 = 0 at he
            nlinarith [sq_pos_of_pos hR]
          · filter_upwards [nearBot (strictBot hp0), nearTop (strictTop hpL)]
              with a ha0 haL
            change
              (a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L) ↔
                a 0 ^ 2 + a 1 ^ 2 - R ^ 2 ≤ 0
            constructor
            · intro ha
              linarith [ha.1]
            · intro ha
              exact ⟨by linarith, ha0.le, haL.le⟩
    · have hradlt : p 0 ^ 2 + p 1 ^ 2 < R ^ 2 := by
        by_contra hn
        exact hside (le_antisymm hpD.1 (le_of_not_gt hn))
      by_cases hp0 : p 2 = 0
      · apply Or.inl
        refine ⟨fun a : Space => -a 2, ?_, ?_, ?_, ?_⟩
        · exact (hcoord 2).neg.contDiffAt
        · simp [hp0]
        · have hd : HasFDerivAt (fun a : Space => -a 2) (-(e 2)) p :=
            (e 2).hasFDerivAt.neg
          rw [hd.fderiv]
          intro hzero
          have he := congrArg
            (fun f : Space →L[ℝ] ℝ => f (!₂[0, 0, 1] : Space)) hzero
          change -(1 : ℝ) = 0 at he
          norm_num at he
        · have hpL : p 2 < L := by simpa only [hp0] using hL
          filter_upwards [nearRad hradlt, nearTop hpL] with a haR haL
          change
            (a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L) ↔ -a 2 ≤ 0
          constructor
          · intro ha
            linarith [ha.2.1]
          · intro ha
            exact ⟨haR.le, by linarith, haL.le⟩
      · by_cases hpL : p 2 = L
        · apply Or.inl
          refine ⟨fun a : Space => a 2 - L, ?_, ?_, ?_, ?_⟩
          · exact ((hcoord 2).sub contDiff_const).contDiffAt
          · exact sub_eq_zero.mpr hpL
          · have hd : HasFDerivAt (fun a : Space => a 2 - L) (e 2) p :=
              (e 2).hasFDerivAt.sub_const L
            rw [hd.fderiv]
            intro hzero
            have he := congrArg
              (fun f : Space →L[ℝ] ℝ => f (!₂[0, 0, 1] : Space)) hzero
            change (1 : ℝ) = 0 at he
            norm_num at he
          · have hp0pos : 0 < p 2 := by simpa only [hpL] using hL
            filter_upwards [nearRad hradlt, nearBot hp0pos] with a haR ha0
            change
              (a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L) ↔ a 2 - L ≤ 0
            constructor
            · intro ha
              linarith [ha.2.2]
            · intro ha
              exact ⟨haR.le, ha0.le, by linarith⟩
        · exfalso
          have hnear : ∀ᶠ a : Space in 𝓝 p, a ∈ (cylinder R L).carrier := by
            filter_upwards
              [nearRad hradlt, nearBot (strictBot hp0), nearTop (strictTop hpL)]
              with a haR ha0 haL
            exact ⟨haR.le, ha0.le, haL.le⟩
          exact hp.2 (mem_interior_iff_mem_nhds.mpr hnear)

/-- In a convex region every curve can be deformed into every other curve with the same ends. -/
theorem canDeform_of_convex {D : Set Space} (hD : Convex ℝ D) {T : ℝ} {c x : ℝ → Space} (hT : 0 ≤ T)
    (hc : ContinuousOn c (Icc 0 T)) (hx : ContinuousOn x (Icc 0 T)) (hcD : ∀ t ∈ Icc 0 T, c t ∈ D)
    (hxD : ∀ t ∈ Icc 0 T, x t ∈ D) (h0 : x 0 = c 0) (h1 : x T = c T) : CanDeform D T c x := by
  refine ⟨fun r t => (1 - r) • c t + r • x t, ?_, ?_, ?_, ?_⟩
  · have hc' : ContinuousOn (fun q : ℝ × ℝ => c q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      hc.comp continuous_snd.continuousOn (fun q hq => hq.2)
    have hx' : ContinuousOn (fun q : ℝ × ℝ => x q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      hx.comp continuous_snd.continuousOn (fun q hq => hq.2)
    have hw : Continuous (fun q : ℝ × ℝ => (1 : ℝ) - q.1) :=
      continuous_const.sub continuous_fst
    exact (hw.continuousOn.smul hc').add (continuous_fst.continuousOn.smul hx')
  · intro r hr t ht
    exact hD (hcD t ht) (hxD t ht) (sub_nonneg.mpr hr.2) hr.1 (by ring)
  · intro t ht
    constructor <;> simp
  · intro r hr
    constructor
    · change (1 - r) • c 0 + r • x 0 = c 0
      rw [h0, ← add_smul]
      simp
    · change (1 - r) • c T + r • x T = c T
      rw [h1, ← add_smul]
      simp

/-- The helix through a point of the cylinder is a field line of the rope that runs from wall to wall. -/
theorem isTiedLine_helix (hR : 0 < R) (hL : 0 < L) (hr : P.IsRope R L Q b) {r : ℝ} (hrR : r ∈ Icc 0 R) (θ₀ : ℝ) :
    P.IsTiedLine (helix r θ₀ (Q r * b r) (b r)) (L / b r) := by
  have hb : 0 < b r := hr.pos r hrR
  have htime : 0 < L / b r := div_pos hL hb
  have hm : ∀ t ∈ Icc 0 (L / b r),
      helix r θ₀ (Q r * b r) (b r) t ∈ P.region.carrier := by
    intro t ht
    rw [hr.region_eq]
    exact helix_mem_cylinder hrR hb ht
  have hrad (t : ℝ) :
      (helix r θ₀ (Q r * b r) (b r) t) 0 ^ 2 +
        (helix r θ₀ (Q r * b r) (b r) t) 1 ^ 2 ≤ R ^ 2 := by
    rw [helix_radius_sq]
    exact radius_sq_le hrR
  have h0 : helix r θ₀ (Q r * b r) (b r) 0 ∈ P.region.held := by
    rw [hr.region_eq]
    refine ⟨hrad 0, Or.inl ?_⟩
    simp [helix]
  have hT : helix r θ₀ (Q r * b r) (b r) (L / b r) ∈ P.region.held := by
    rw [hr.region_eq]
    refine ⟨hrad (L / b r), Or.inr ?_⟩
    change b r * (L / b r) = L
    field_simp [ne_of_gt hb]
  refine ⟨⟨htime, hm, ?_, ?_, Or.inl ⟨h0, hT⟩⟩, h0, hT⟩
  · intro t ht
    rw [hr.field_eq _ (hm t ht)]
    exact (hasDerivAt_rope_helix Q b hrR.1 θ₀ t).hasDerivWithinAt
  · intro t ht hheld
    rw [hr.region_eq] at hheld
    change (helix r θ₀ (Q r * b r) (b r) t) 0 ^ 2 +
        (helix r θ₀ (Q r * b r) (b r) t) 1 ^ 2 ≤ R ^ 2 ∧
      ((helix r θ₀ (Q r * b r) (b r) t) 2 = 0 ∨
        (helix r θ₀ (Q r * b r) (b r) t) 2 = L) at hheld
    have hzpos : 0 < b r * t := mul_pos hb ht.1
    have hzlt : b r * t < L := by
      have h := (lt_div_iff₀ hb).mp ht.2
      nlinarith
    rcases hheld.2 with hz | hz
    · change b r * t = 0 at hz
      linarith
    · change b r * t = L at hz
      linarith

/-- Every point of the cylinder lies on such a helix. -/
theorem exists_helix (hR : 0 < R) (hL : 0 < L) (hr : P.IsRope R L Q b) {a : Space} (ha : a ∈ P.region.carrier) :
    ∃ r ∈ Icc 0 R, ∃ θ₀, a ∈ helix r θ₀ (Q r * b r) (b r) '' Icc 0 (L / b r) := by
  have ha' : a ∈ (cylinder R L).carrier := by
    rw [← hr.region_eq]
    exact ha
  change a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L at ha'
  let r : ℝ := axisDist a
  have hrnonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    dsimp [r, axisDist]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrR : r ∈ Icc 0 R := by
    refine ⟨hrnonneg, ?_⟩
    by_contra h
    have hRr : R < r := lt_of_not_ge h
    have hp : 0 < (r - R) * (r + R) :=
      mul_pos (sub_pos.mpr hRr) (by linarith)
    nlinarith [ha'.1, hrsq]
  have hb : 0 < b r := hr.pos r hrR
  obtain ⟨θ, hθ0, hθ1⟩ := exists_polar_coordinates a
  let t : ℝ := a 2 / b r
  have hheight : b r * t = a 2 := by
    dsimp [t]
    field_simp [ne_of_gt hb]
  have ht : t ∈ Icc 0 (L / b r) := by
    constructor
    · dsimp [t]
      exact div_nonneg ha'.2.1 hb.le
    · apply (le_div_iff₀ hb).2
      nlinarith [ha'.2.2, hheight]
  have hang : (θ - (Q r * b r) * t) + (Q r * b r) * t = θ :=
    sub_add_cancel _ _
  refine ⟨r, hrR, θ - (Q r * b r) * t, t, ht, ?_⟩
  ext i
  fin_cases i
  · change r * Real.cos ((θ - (Q r * b r) * t) + (Q r * b r) * t) = a 0
    rw [hang]
    exact hθ0.symm
  · change r * Real.sin ((θ - (Q r * b r) * t) + (Q r * b r) * t) = a 1
    rw [hang]
    exact hθ1.symm
  · change b r * t = a 2
    exact hheight

private theorem axisDist_mem_cylinder {a : Space} (hR : 0 ≤ R)
    (ha : a ∈ (cylinder R L).carrier) : axisDist a ∈ Icc 0 R := by
  change a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L at ha
  have hn : 0 ≤ axisDist a := Real.sqrt_nonneg _
  have hs : axisDist a ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    unfold axisDist
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨hn, ?_⟩
  by_contra h
  have hlt : R < axisDist a := lt_of_not_ge h
  have hp : 0 < (axisDist a - R) * (axisDist a + R) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith [ha.1, hs]

private theorem isTraj_of_line {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    FieldLines.IsTraj P c T := by
  intro s hs
  rw [uIcc_of_le hc.pos.le] at hs ⊢
  exact ⟨hc.hasDerivWithinAt s hs, hc.mem s hs⟩

/-- Every field line of the rope that runs from wall to wall is such a helix. -/
theorem eq_helix_of_isTiedLine (hR : 0 < R) (hL : 0 < L) (hP : P.region.IsFlux P.field) (hr : P.IsRope R L Q b)
    {c : ℝ → Space} {T : ℝ} (hc : P.IsTiedLine c T) :
    ∃ r ∈ Icc 0 R, ∃ θ₀, T = L / b r ∧ ∀ t ∈ Icc 0 T, c t = helix r θ₀ (Q r * b r) (b r) t := by
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hc.1.pos.le⟩
  have htT : T ∈ Icc 0 T := ⟨hc.1.pos.le, le_rfl⟩
  have hcyl (t : ℝ) (ht : t ∈ Icc 0 T) :
      c t ∈ (cylinder R L).carrier := by
    rw [← hr.region_eq]
    exact hc.1.mem t ht
  let e : Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => c s 2) (b (axisDist (c t))) (Icc 0 T) t := by
    have hd' := e.hasFDerivAt.comp_hasDerivWithinAt t
      (hc.1.hasDerivWithinAt t ht)
    change HasDerivWithinAt (fun s => c s 2) ((P.field (c t)) 2) (Icc 0 T) t at hd'
    rw [hr.field_eq _ (hc.1.mem t ht)] at hd'
    exact hd'
  have hcc : ContinuousOn c (Icc 0 T) := by
    intro t ht
    exact (hc.1.hasDerivWithinAt t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t => c t 2) (Icc 0 T) :=
    e.continuous.comp_continuousOn hcc
  have hmono : StrictMonoOn (fun t => c t 2) (Icc 0 T) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) T)
      hcont (f' := fun t => b (axisDist (c t))) ?_ ?_
    · intro t ht
      exact (hd t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact hr.pos _ (axisDist_mem_cylinder hR.le (hcyl t (interior_subset ht)))
  have hinc : c 0 2 < c T 2 := hmono ht0 htT hc.1.pos
  have hheld0 : c 0 ∈ (cylinder R L).held := by
    rw [← hr.region_eq]
    exact hc.2.1
  have hheldT : c T ∈ (cylinder R L).held := by
    rw [← hr.region_eq]
    exact hc.2.2
  have hz0 : c 0 2 = 0 := by
    rcases hheld0.2 with h | h
    · exact h
    · exfalso
      have hupper := (hcyl T htT).2.2
      linarith
  have hzT : c T 2 = L := by
    rcases hheldT.2 with h | h
    · exfalso
      linarith
    · exact h
  let r : ℝ := axisDist (c 0)
  have hrR : r ∈ Icc 0 R :=
    axisDist_mem_cylinder hR.le (hcyl 0 ht0)
  have hb : 0 < b r := hr.pos r hrR
  obtain ⟨θ₀, hθ0, hθ1⟩ := exists_polar_coordinates (c 0)
  have hstart : c 0 = helix r θ₀ (Q r * b r) (b r) 0 := by
    ext i
    fin_cases i
    · simpa [helix] using hθ0
    · simpa [helix] using hθ1
    · simpa [helix] using hz0
  let S : ℝ := L / b r
  have hSpos : 0 < S := div_pos hL hb
  have hh : P.IsTiedLine (helix r θ₀ (Q r * b r) (b r)) S :=
    isTiedLine_helix hR hL hr hrR θ₀
  have hct := isTraj_of_line hc.1
  have hht := isTraj_of_line hh.1
  have hcommon (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ T) (huS : u ≤ S) :
      c u = helix r θ₀ (Q r * b r) (b r) u := by
    have huT' : u ∈ uIcc 0 T := by
      rw [uIcc_of_le hc.1.pos.le]
      exact ⟨hu0, huT⟩
    have huS' : u ∈ uIcc 0 S := by
      rw [uIcc_of_le hSpos.le]
      exact ⟨hu0, huS⟩
    exact FieldLines.IsTraj.unique hP (hct.mono huT') (hht.mono huS')
      hstart u (by
        rw [uIcc_of_le hu0]
        exact ⟨hu0, le_rfl⟩)
  have htime : T = S := by
    apply le_antisymm
    · by_contra h
      have hST : S < T := lt_of_not_ge h
      have heq := congrArg (fun a : Space => a 2)
        (hcommon S hSpos.le hST.le le_rfl)
      have hzS : c S 2 = L := by
        calc
          c S 2 = b r * S := heq
          _ = L := by
            dsimp [S]
            field_simp [ne_of_gt hb]
      have hincST : c S 2 < c T 2 :=
        hmono ⟨hSpos.le, hST.le⟩ htT hST
      linarith
    · by_contra h
      have hTS : T < S := lt_of_not_ge h
      have heq := congrArg (fun a : Space => a 2)
        (hcommon T hc.1.pos.le le_rfl hTS.le)
      have hz : c T 2 = b r * T := heq
      have hbound : b r * T < L := by
        have hdiv : T < L / b r := hTS
        have hmul := (lt_div_iff₀ hb).mp hdiv
        nlinarith
      linarith
  refine ⟨r, hrR, θ₀, htime, ?_⟩
  intro t ht
  exact hcommon t ht.1 ht.2 (by
    rw [← htime]
    exact ht.2)

end PlasmaEnergy
