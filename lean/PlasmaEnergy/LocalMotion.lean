-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Local
public import PlasmaEnergy.Tent

public section

/-!
# Periodic extension of a local family of maps
-/

open scoped ContDiff
open Set

noncomputable section

namespace PlasmaEnergy

private theorem coords_axes_apply (vert : Bool) (p : (ℝ × ℝ) × ℝ) :
    coords vert (axes vert p) = p := by
  cases vert <;> rfl

private theorem axes_coords_apply (vert : Bool) (a : Space) :
    axes vert (coords vert a) = a := by
  cases vert <;> ext i <;> fin_cases i <;> rfl

private theorem height_coords_apply (vert : Bool) (a : Space) :
    height vert (coords vert a).1 = a 2 := by
  cases vert <;> rfl

private theorem det_axes_conj (vert : Bool)
    (A : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) :
    ((axes vert).comp (A.comp (coords vert))).det = A.det := by
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] Space :=
    { (axes vert).toLinearMap with
      invFun := coords vert
      left_inv := coords_axes_apply vert
      right_inv := axes_coords_apply vert }
  change LinearMap.det
      (e.toLinearMap.comp (A.toLinearMap.comp e.symm.toLinearMap)) =
    LinearMap.det A.toLinearMap
  simpa only [LinearMap.comp_assoc] using LinearMap.det_conj A.toLinearMap e

/-- The transverse coordinate reduced to the interval centred at zero. -/
private def motionReduced (L₁ y₀ s : ℝ) : ℝ :=
  L₁ * Int.fract ((s - y₀ + L₁ / 2) / L₁) - L₁ / 2

/-- The periodic extension is obtained by periodically extending the displacement. -/
private def motionExtension (vert : Bool) (L₁ y₀ : ℝ)
    (F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (t : ℝ) (a : Space) : Space :=
  a + axes vert
    (F t ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2) -
      ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2))

private theorem motionReduced_at_place {L₁ y₀ y : ℝ}
    (hL : 0 < L₁) (hy : |y| < L₁ / 2) :
    motionReduced L₁ y₀ (y₀ + y) = y := by
  have hy' := abs_lt.mp hy
  have hlo : 0 ≤ (y₀ + y - y₀ + L₁ / 2) / L₁ :=
    div_nonneg (by linarith) (le_of_lt hL)
  have hhi : (y₀ + y - y₀ + L₁ / 2) / L₁ < 1 :=
    (div_lt_one hL).2 (by linarith)
  unfold motionReduced
  rw [Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
  field_simp [ne_of_gt hL] <;> ring

private theorem motionReduced_add_period {L₁ : ℝ} (hL : 0 < L₁)
    (y₀ s : ℝ) :
    motionReduced L₁ y₀ (s + L₁) = motionReduced L₁ y₀ s := by
  have he : (s + L₁ - y₀ + L₁ / 2) / L₁ =
      (s - y₀ + L₁ / 2) / L₁ + 1 := by
    field_simp [ne_of_gt hL] <;> ring
  unfold motionReduced
  rw [he, Int.fract_add_one]

private theorem motionReduced_mem {L₁ : ℝ} (hL : 0 < L₁)
    (y₀ s : ℝ) :
    motionReduced L₁ y₀ s ∈ Ico (-L₁ / 2) (L₁ / 2) := by
  have h0 := mul_nonneg (le_of_lt hL)
    (Int.fract_nonneg ((s - y₀ + L₁ / 2) / L₁))
  have h1 := mul_lt_mul_of_pos_left
    (Int.fract_lt_one ((s - y₀ + L₁ / 2) / L₁)) hL
  dsimp only [motionReduced]
  constructor <;> nlinarith

/-- Replacing the reduced coordinate does not change the integer indexing its period. -/
private theorem motionReduced_transport {L₁ : ℝ} (hL : 0 < L₁)
    (y₀ s z : ℝ) (hz : z ∈ Ico (-L₁ / 2) (L₁ / 2)) :
    motionReduced L₁ y₀ (s - motionReduced L₁ y₀ s + z) = z := by
  let x : ℝ := (s - y₀ + L₁ / 2) / L₁
  let n : ℤ := ⌊x⌋
  have he : L₁ * x = s - y₀ + L₁ / 2 := by
    dsimp only [x]
    field_simp [ne_of_gt hL] <;> ring
  have hn : s - motionReduced L₁ y₀ s = y₀ + L₁ * (n : ℝ) := by
    change s - (L₁ * Int.fract x - L₁ / 2) = y₀ + L₁ * (n : ℝ)
    rw [show Int.fract x = x - (n : ℝ) from rfl]
    nlinarith [he]
  have harg :
      (s - motionReduced L₁ y₀ s + z - y₀ + L₁ / 2) / L₁ =
        (z + L₁ / 2) / L₁ + (n : ℝ) := by
    rw [hn]
    field_simp [ne_of_gt hL] <;> ring
  have hlo : 0 ≤ (z + L₁ / 2) / L₁ :=
    div_nonneg (by linarith [hz.1]) (le_of_lt hL)
  have hhi : (z + L₁ / 2) / L₁ < 1 :=
    (div_lt_one hL).2 (by linarith [hz.2])
  change L₁ * Int.fract
    ((s - motionReduced L₁ y₀ s + z - y₀ + L₁ / 2) / L₁) - L₁ / 2 = z
  rw [harg, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
  field_simp [ne_of_gt hL] <;> ring

/-- Moving the centre by the integer period of a point leaves reduction unchanged. -/
private theorem motionReduced_recenter {L₁ : ℝ} (hL : 0 < L₁)
    (y₀ s x : ℝ) :
    motionReduced L₁ (s - motionReduced L₁ y₀ s) x =
      motionReduced L₁ y₀ x := by
  let z : ℝ := (s - y₀ + L₁ / 2) / L₁
  let n : ℤ := ⌊z⌋
  have hz : L₁ * z = s - y₀ + L₁ / 2 := by
    dsimp only [z]
    field_simp [ne_of_gt hL] <;> ring
  have hc : s - motionReduced L₁ y₀ s = y₀ + L₁ * (n : ℝ) := by
    change s - (L₁ * Int.fract z - L₁ / 2) = y₀ + L₁ * (n : ℝ)
    rw [show Int.fract z = z - (n : ℝ) from rfl]
    nlinarith [hz]
  have he :
      (x - (y₀ + L₁ * (n : ℝ)) + L₁ / 2) / L₁ =
        (x - y₀ + L₁ / 2) / L₁ + ((-n : ℤ) : ℝ) := by
    push_cast
    field_simp [ne_of_gt hL] <;> ring
  rw [hc]
  unfold motionReduced
  rw [he, Int.fract_add_intCast]

/-- Near a seam, the reduced coordinate lies outside the support of the displacement. -/
private theorem motionReduced_outside_near_seam {L₁ y₁ : ℝ}
    (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (y₀ s x : ℝ)
    (hs : motionReduced L₁ y₀ s = -L₁ / 2)
    (hx : |x - s| < L₁ / 2 - y₁) :
    y₁ ≤ |motionReduced L₁ y₀ x| := by
  have hL : 0 < L₁ := by linarith
  have hx' := abs_lt.mp hx
  by_cases h : 0 ≤ x - s
  · have hz : x - s - L₁ / 2 ∈ Ico (-L₁ / 2) (L₁ / 2) := by
      constructor <;> linarith
    have he :
        x = s - motionReduced L₁ y₀ s + (x - s - L₁ / 2) := by
      rw [hs]
      ring
    have hr : motionReduced L₁ y₀ x = x - s - L₁ / 2 := by
      calc
        motionReduced L₁ y₀ x =
            motionReduced L₁ y₀
              (s - motionReduced L₁ y₀ s + (x - s - L₁ / 2)) :=
          congrArg (motionReduced L₁ y₀) he
        _ = x - s - L₁ / 2 :=
          motionReduced_transport hL y₀ s (x - s - L₁ / 2) hz
    rw [hr]
    exact le_trans (by linarith : y₁ ≤ -(x - s - L₁ / 2)) (neg_le_abs _)
  · have hn : x - s < 0 := lt_of_not_ge h
    have hz : x - s + L₁ / 2 ∈ Ico (-L₁ / 2) (L₁ / 2) := by
      constructor <;> linarith
    have he :
        x + L₁ = s - motionReduced L₁ y₀ s + (x - s + L₁ / 2) := by
      rw [hs]
      ring
    have hr : motionReduced L₁ y₀ x = x - s + L₁ / 2 := by
      calc
        motionReduced L₁ y₀ x = motionReduced L₁ y₀ (x + L₁) :=
          (motionReduced_add_period hL y₀ x).symm
        _ = motionReduced L₁ y₀
              (s - motionReduced L₁ y₀ s + (x - s + L₁ / 2)) :=
          congrArg (motionReduced L₁ y₀) he
        _ = x - s + L₁ / 2 :=
          motionReduced_transport hL y₀ s (x - s + L₁ / 2) hz
    rw [hr]
    exact le_trans (by linarith : y₁ ≤ x - s + L₁ / 2) (le_abs_self _)

section Construction

variable {vert : Bool} {L₀ L₁ H y₁ : ℝ}
  {F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}

private theorem motionExtension_place (hL : 0 < L₁) (y₀ t : ℝ)
    (p : (ℝ × ℝ) × ℝ) (hp : |p.2| < L₁ / 2) :
    motionExtension vert L₁ y₀ F t (place vert y₀ p) =
      place vert y₀ (F t p) := by
  unfold motionExtension
  simp only [place, coords_axes_apply,
    motionReduced_at_place (y₀ := y₀) hL hp]
  change axes vert (p.1, y₀ + p.2) + axes vert (F t p - p) =
    axes vert ((F t p).1, y₀ + (F t p).2)
  rw [← map_add]
  apply congrArg (axes vert)
  ext <;> simp <;> ring

private theorem motionExtension_start (hF : IsLocalMotion vert L₀ H y₁ F)
    (y₀ : ℝ) (a : Space) :
    motionExtension vert L₁ y₀ F 0 a = a := by
  simp only [motionExtension, hF.start, sub_self, map_zero, add_zero]

/-- The displacement vanishes near the ends of a transverse period, so its periodic extension is smooth. -/
private theorem motionExtension_contDiff (hF : IsLocalMotion vert L₀ H y₁ F)
    (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (y₀ : ℝ) :
    ContDiff ℝ ∞
      (fun q : ℝ × Space => motionExtension vert L₁ y₀ F q.1 q.2) := by
  have hL : 0 < L₁ := by linarith
  let f : ℝ × (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) × ℝ :=
    fun q => F q.2.1 (q.2.2, q.1 - L₁ / 2) - (q.2.2, q.1 - L₁ / 2)
  have hf : ContDiff ℝ ∞ f := by
    dsimp only [f]
    have hc : ContDiff ℝ ∞
        (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
          (q.2.1, (q.2.2, q.1 - L₁ / 2))) := by
      fun_prop
    exact (hF.contDiff.comp hc).sub (by fun_prop)
  have hzero : ∀ (s : ℝ) (x : ℝ × (ℝ × ℝ)),
      s ≤ L₁ / 2 - y₁ ∨ L₁ / 2 + y₁ ≤ s → f (s, x) = 0 := by
    intro s x hs
    have hout : y₁ ≤ |s - L₁ / 2| := by
      rcases hs with hs | hs
      · exact le_trans (by linarith : y₁ ≤ -(s - L₁ / 2)) (neg_le_abs _)
      · exact le_trans (by linarith : y₁ ≤ s - L₁ / 2) (le_abs_self _)
    dsimp only [f]
    rw [hF.outside x.1 x.2 (s - L₁ / 2) hout, sub_self]
  have hper : ContDiff ℝ ∞
      (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
        f (L₁ * Int.fract (q.1 / L₁), q.2)) :=
    contDiff_fract hf
      (a := L₁ / 2 - y₁) (b := L₁ / 2 + y₁) (p := L₁)
      (by linarith) (by linarith) hL hzero
  have hc : ContDiff ℝ ∞
      (fun q : ℝ × Space =>
        ((coords vert q.2).2 - y₀ + L₁ / 2,
          (q.1, (coords vert q.2).1))) := by
    fun_prop
  have hd : ContDiff ℝ ∞
      (fun q : ℝ × Space =>
        F q.1 ((coords vert q.2).1, motionReduced L₁ y₀ (coords vert q.2).2) -
          ((coords vert q.2).1, motionReduced L₁ y₀ (coords vert q.2).2)) := by
    simpa only [Function.comp_def, f, motionReduced] using hper.comp hc
  simpa only [motionExtension, Function.comp_def] using
    (contDiff_snd.add ((axes vert).contDiff.comp hd))

private theorem motionExtension_height (y₀ t : ℝ) (a : Space) :
    (motionExtension vert L₁ y₀ F t a) 2 =
      height vert
        (F t ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2)).1 := by
  calc
    (motionExtension vert L₁ y₀ F t a) 2 =
        height vert (coords vert (motionExtension vert L₁ y₀ F t a)).1 :=
      (height_coords_apply vert _).symm
    _ = height vert
        (F t ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2)).1 := by
      simp only [motionExtension, map_add, coords_axes_apply]
      cases vert <;> simp [height] <;> ring

private theorem motionExtension_mem_carrier
    (hF : IsLocalMotion vert L₀ H y₁ F) (y₀ t : ℝ) (a : Space) :
    motionExtension vert L₁ y₀ F t a ∈ (straightLayer vert L₀ L₁ H).carrier ↔
      a ∈ (straightLayer vert L₀ L₁ H).carrier := by
  change (motionExtension vert L₁ y₀ F t a) 2 ∈ Icc (0 : ℝ) H ↔
    a 2 ∈ Icc (0 : ℝ) H
  rw [motionExtension_height, hF.strip, height_coords_apply]

private theorem motionExtension_held (hF : IsLocalMotion vert L₀ H y₁ F)
    (y₀ t : ℝ) :
    ∀ a ∈ (straightLayer vert L₀ L₁ H).held,
      motionExtension vert L₁ y₀ F t a = a := by
  intro a ha
  cases vert with
  | false =>
      change False at ha
      exact ha.elim
  | true =>
      change a 2 = 0 ∨ a 2 = H at ha
      have hf := hF.held rfl t (coords true a).1
        (motionReduced L₁ y₀ (coords true a).2) ha
      simp only [motionExtension, hf, sub_self, map_zero, add_zero]

/-- A bijection that fixes the exterior of the smaller slab preserves the reduced slab. -/
private theorem motionLocal_reduced_mem_iff
    (hF : IsLocalMotion vert L₀ H y₁ F) (hy : 2 * y₁ < L₁)
    (t : ℝ) (p : (ℝ × ℝ) × ℝ) :
    (F t p).2 ∈ Ico (-L₁ / 2) (L₁ / 2) ↔
      p.2 ∈ Ico (-L₁ / 2) (L₁ / 2) := by
  constructor
  · intro hp
    by_cases hout : y₁ ≤ |p.2|
    · have he : F t p = p := hF.outside t p.1 p.2 hout
      simpa only [he] using hp
    · have hab : |p.2| < L₁ / 2 :=
        lt_trans (lt_of_not_ge hout) (by linarith)
      exact ⟨by linarith [(abs_lt.mp hab).1], (abs_lt.mp hab).2⟩
  · intro hp
    by_cases hout : y₁ ≤ |(F t p).2|
    · have hfix : F t (F t p) = F t p :=
        hF.outside t (F t p).1 (F t p).2 hout
      have he : F t p = p := (hF.bijective t).1 hfix
      simpa only [he] using hp
    · have hab : |(F t p).2| < L₁ / 2 :=
        lt_trans (lt_of_not_ge hout) (by linarith)
      exact ⟨by linarith [(abs_lt.mp hab).1], (abs_lt.mp hab).2⟩

private theorem motionExtension_coords (y₀ t : ℝ) (a : Space) :
    coords vert (motionExtension vert L₁ y₀ F t a) =
      ((F t ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2)).1,
        (coords vert a).2 - motionReduced L₁ y₀ (coords vert a).2 +
          (F t ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2)).2) := by
  simp only [motionExtension, map_add, coords_axes_apply]
  ext <;> simp <;> ring

private theorem motionExtension_reduced_coords
    (hF : IsLocalMotion vert L₀ H y₁ F)
    (hL : 0 < L₁) (hy : 2 * y₁ < L₁) (y₀ t : ℝ) (a : Space) :
    ((coords vert (motionExtension vert L₁ y₀ F t a)).1,
      motionReduced L₁ y₀ (coords vert (motionExtension vert L₁ y₀ F t a)).2) =
        F t ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2) := by
  rw [motionExtension_coords]
  apply Prod.ext
  · rfl
  · exact motionReduced_transport hL y₀ (coords vert a).2 _
      ((motionLocal_reduced_mem_iff hF hy t _).2
        (motionReduced_mem hL y₀ (coords vert a).2))

/-- Each transverse strip is preserved, and on each strip the extension is conjugate to the local bijection. -/
private theorem motionExtension_bijective (hF : IsLocalMotion vert L₀ H y₁ F)
    (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (y₀ t : ℝ) :
    Function.Bijective (motionExtension vert L₁ y₀ F t) := by
  have hL : 0 < L₁ := by linarith
  constructor
  · intro a b hab
    have hR :
        ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2) =
          ((coords vert b).1, motionReduced L₁ y₀ (coords vert b).2) := by
      apply (hF.bijective t).1
      rw [← motionExtension_reduced_coords hF hL hy y₀ t a,
        ← motionExtension_reduced_coords hF hL hy y₀ t b, hab]
    unfold motionExtension at hab
    rw [hR] at hab
    exact add_right_cancel hab
  · intro b
    let q : (ℝ × ℝ) × ℝ :=
      ((coords vert b).1, motionReduced L₁ y₀ (coords vert b).2)
    obtain ⟨p, hp⟩ := (hF.bijective t).2 q
    have hpmem : p.2 ∈ Ico (-L₁ / 2) (L₁ / 2) := by
      apply (motionLocal_reduced_mem_iff hF hy t p).1
      rw [hp]
      exact motionReduced_mem hL y₀ (coords vert b).2
    let a : Space := b + axes vert (p - q)
    have hca : coords vert a = coords vert b + (p - q) := by
      simp only [a, map_add, coords_axes_apply]
    have ha :
        ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2) = p := by
      apply Prod.ext
      · rw [hca]
        change (coords vert b).1 + (p.1 - q.1) = p.1
        dsimp only [q]
        abel
      · change motionReduced L₁ y₀ (coords vert a).2 = p.2
        have hs : (coords vert a).2 =
            (coords vert b).2 - motionReduced L₁ y₀ (coords vert b).2 + p.2 := by
          rw [hca]
          change (coords vert b).2 + (p.2 - q.2) =
            (coords vert b).2 - motionReduced L₁ y₀ (coords vert b).2 + p.2
          dsimp only [q]
          ring
        rw [hs]
        exact motionReduced_transport hL y₀ (coords vert b).2 p.2 hpmem
    refine ⟨a, ?_⟩
    calc
      motionExtension vert L₁ y₀ F t a = a + axes vert (q - p) := by
        unfold motionExtension
        rw [ha, hp]
      _ = b := by
        dsimp only [a]
        simp only [map_sub]
        abel

/-- Inside a transverse period the derivative is the conjugate of the local derivative. -/
private theorem motionExtension_fderiv (hF : IsLocalMotion vert L₀ H y₁ F)
    (hL : 0 < L₁) (y₀ t : ℝ) (p : (ℝ × ℝ) × ℝ) (hp : |p.2| < L₁ / 2) :
    fderiv ℝ (motionExtension vert L₁ y₀ F t) (place vert y₀ p) =
      (axes vert).comp ((fderiv ℝ (F t) p).comp (coords vert)) := by
  let b : (ℝ × ℝ) × ℝ := (0, y₀)
  have hcoord : coords vert (place vert y₀ p) - b = p := by
    dsimp only [place]
    rw [coords_axes_apply]
    ext <;> simp [b] <;> ring
  have hFt : ContDiff ℝ ∞ (F t) := by
    have hc : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => (t, r)) := by
      fun_prop
    exact hF.contDiff.comp hc
  have hdF : HasFDerivAt (F t) (fderiv ℝ (F t) p) p :=
    (hFt.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hchart : HasFDerivAt
      (fun a : Space => coords vert a - b) (coords vert) (place vert y₀ p) :=
    (coords vert).hasFDerivAt.sub_const b
  have hdF' : HasFDerivAt (F t) (fderiv ℝ (F t) p)
      (coords vert (place vert y₀ p) - b) := by
    rw [hcoord]
    exact hdF
  have hinner : HasFDerivAt
      (fun a : Space => F t (coords vert a - b))
      ((fderiv ℝ (F t) p).comp (coords vert)) (place vert y₀ p) :=
    hdF'.comp (place vert y₀ p) hchart
  have hg : HasFDerivAt
      (fun a : Space => axes vert (F t (coords vert a - b) + b))
      ((axes vert).comp ((fderiv ℝ (F t) p).comp (coords vert)))
      (place vert y₀ p) :=
    (axes vert).hasFDerivAt.comp (place vert y₀ p) (hinner.add_const b)
  have hc : Continuous (fun a : Space => |(coords vert a).2 - y₀|) := by
    fun_prop
  have hnear : ∀ᶠ a in nhds (place vert y₀ p),
      |(coords vert a).2 - y₀| < L₁ / 2 :=
    (isOpen_lt hc continuous_const).mem_nhds (by
      simpa [place, coords_axes_apply] using hp)
  have heq :
      motionExtension vert L₁ y₀ F t =ᶠ[nhds (place vert y₀ p)]
        (fun a : Space => axes vert (F t (coords vert a - b) + b)) := by
    filter_upwards [hnear] with a ha
    have hpa : place vert y₀ (coords vert a - b) = a := by
      calc
        place vert y₀ (coords vert a - b) = axes vert (coords vert a) := by
          apply congrArg (axes vert)
          ext <;> simp [b] <;> ring
        _ = a := axes_coords_apply vert a
    have hz : |(coords vert a - b).2| < L₁ / 2 := by
      simpa only [Prod.snd_sub, b] using ha
    have h := motionExtension_place (vert := vert) (F := F) hL y₀ t
      (coords vert a - b) hz
    rw [hpa] at h
    calc
      motionExtension vert L₁ y₀ F t a =
          place vert y₀ (F t (coords vert a - b)) := h
      _ = axes vert (F t (coords vert a - b) + b) := by
        apply congrArg (axes vert)
        ext <;> simp [b] <;> ring
  exact heq.fderiv_eq.trans hg.fderiv

/-- Recentering at the period containing a point gives the same derivative formula. -/
private theorem motionExtension_fderiv_reduced
    (hF : IsLocalMotion vert L₀ H y₁ F) (hL : 0 < L₁)
    (y₀ t : ℝ) (a : Space)
    (ha : |motionReduced L₁ y₀ (coords vert a).2| < L₁ / 2) :
    fderiv ℝ (motionExtension vert L₁ y₀ F t) a =
      (axes vert).comp
        ((fderiv ℝ (F t)
          ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2)).comp
            (coords vert)) := by
  let c : ℝ := (coords vert a).2 - motionReduced L₁ y₀ (coords vert a).2
  let p : (ℝ × ℝ) × ℝ :=
    ((coords vert a).1, motionReduced L₁ y₀ (coords vert a).2)
  have hplace : place vert c p = a := by
    change axes vert
      ((coords vert a).1, c + motionReduced L₁ y₀ (coords vert a).2) = a
    have hc : c + motionReduced L₁ y₀ (coords vert a).2 = (coords vert a).2 := by
      dsimp only [c]
      ring
    rw [hc]
    exact axes_coords_apply vert a
  have hext :
      motionExtension vert L₁ c F t = motionExtension vert L₁ y₀ F t := by
    funext b
    have hr : motionReduced L₁ c (coords vert b).2 =
        motionReduced L₁ y₀ (coords vert b).2 :=
      motionReduced_recenter hL y₀ (coords vert a).2 (coords vert b).2
    simp only [motionExtension, hr]
  have hd := motionExtension_fderiv hF hL c t p ha
  rw [hext, hplace] at hd
  exact hd

/-- Away from the seams the determinant is preserved by conjugation; near the seams the extension is the identity. -/
private theorem motionExtension_det_pos (hF : IsLocalMotion vert L₀ H y₁ F)
    (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (y₀ t : ℝ) (a : Space) :
    0 < (fderiv ℝ (motionExtension vert L₁ y₀ F t) a).det := by
  have hL : 0 < L₁ := by linarith
  by_cases hi : |motionReduced L₁ y₀ (coords vert a).2| < L₁ / 2
  · rw [motionExtension_fderiv_reduced hF hL y₀ t a hi, det_axes_conj]
    exact hF.det_pos t _
  · have hs : motionReduced L₁ y₀ (coords vert a).2 = -L₁ / 2 := by
      have hm := motionReduced_mem hL y₀ (coords vert a).2
      have hlo : motionReduced L₁ y₀ (coords vert a).2 ≤ -L₁ / 2 := by
        apply le_of_not_gt
        intro hgt
        exact hi (abs_lt.mpr ⟨by linarith, hm.2⟩)
      exact le_antisymm hlo hm.1
    have hc : Continuous
        (fun b : Space => |(coords vert b).2 - (coords vert a).2|) := by
      fun_prop
    have hnear : ∀ᶠ b in nhds a,
        |(coords vert b).2 - (coords vert a).2| < L₁ / 2 - y₁ :=
      (isOpen_lt hc continuous_const).mem_nhds (by
        change |(coords vert a).2 - (coords vert a).2| < L₁ / 2 - y₁
        rw [sub_self, abs_zero]
        linarith)
    have heq : motionExtension vert L₁ y₀ F t =ᶠ[nhds a] id := by
      filter_upwards [hnear] with b hb
      have hout : y₁ ≤ |motionReduced L₁ y₀ (coords vert b).2| :=
        motionReduced_outside_near_seam hy₁ hy y₀
          (coords vert a).2 (coords vert b).2 hs hb
      simp only [motionExtension,
        hF.outside t (coords vert b).1
          (motionReduced L₁ y₀ (coords vert b).2) hout,
        sub_self, map_zero, add_zero, id_eq]
    rw [heq.fderiv_eq, fderiv_id]
    change (0 : ℝ) < LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space)
    rw [LinearMap.det_id]
    exact zero_lt_one

/-- The displacement is invariant under both generators of the layer periods. -/
private theorem motionExtension_periodic (hF : IsLocalMotion vert L₀ H y₁ F)
    (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (y₀ t : ℝ) (a p : Space)
    (hp : p ∈ (straightLayer vert L₀ L₁ H).periods) :
    motionExtension vert L₁ y₀ F t (a + p) =
      motionExtension vert L₁ y₀ F t a + p := by
  have hL : 0 < L₁ := by linarith
  let d : Space → Space := fun b =>
    axes vert
      (F t ((coords vert b).1, motionReduced L₁ y₀ (coords vert b).2) -
        ((coords vert b).1, motionReduced L₁ y₀ (coords vert b).2))
  let S : AddSubgroup Space :=
    { carrier := {q | ∀ b, d (b + q) = d b}
      zero_mem' := by
        intro b
        simp only [add_zero]
      add_mem' := by
        intro q r hq hr b
        calc
          d (b + (q + r)) = d ((b + q) + r) := by rw [add_assoc]
          _ = d (b + q) := hr (b + q)
          _ = d b := hq b
      neg_mem' := by
        intro q hq b
        have he := hq (b + -q)
        simpa only [add_assoc, neg_add_cancel, add_zero] using he.symm }
  have hc₀ : coords vert !₂[L₀, 0, 0] = (planePeriod vert L₀, 0) := by
    cases vert <;> rfl
  have hc₁ : coords vert !₂[0, L₁, 0] = (0, L₁) := by
    cases vert <;> rfl
  have hS : (straightLayer vert L₀ L₁ H).periods ≤ S := by
    change AddSubgroup.closure {!₂[L₀, 0, 0], !₂[0, L₁, 0]} ≤ S
    apply (AddSubgroup.closure_le S).2
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · change ∀ b, d (b + !₂[L₀, 0, 0]) = d b
      intro b
      dsimp only [d]
      simp only [map_add, hc₀, Prod.fst_add, Prod.snd_add, add_zero]
      rw [hF.periodic]
      apply congrArg (axes vert)
      ext <;> simp <;> ring
    · change ∀ b, d (b + !₂[0, L₁, 0]) = d b
      intro b
      dsimp only [d]
      simp only [map_add, hc₁, Prod.fst_add, Prod.snd_add, add_zero,
        motionReduced_add_period hL]
  have hd : d (a + p) = d a := hS hp a
  change (a + p) + d (a + p) = (a + d a) + p
  rw [hd]
  abel

private theorem motionExtension_isPlasmaMap (hF : IsLocalMotion vert L₀ H y₁ F)
    (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (y₀ t : ℝ) :
    (straightLayer vert L₀ L₁ H).IsPlasmaMap (motionExtension vert L₁ y₀ F t) := by
  have hs := motionExtension_contDiff hF hy₁ hy y₀
  have ht : ContDiff ℝ ∞ (motionExtension vert L₁ y₀ F t) := by
    have hc : ContDiff ℝ ∞ (fun a : Space => (t, a)) := by
      fun_prop
    exact hs.comp hc
  refine
    { smooth := ht.smoothUpTo _
      bijOn := ?_
      det_pos := ?_
      periodic := ?_
      held := motionExtension_held hF y₀ t }
  · have hb := motionExtension_bijective hF hy₁ hy y₀ t
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact (motionExtension_mem_carrier hF y₀ t a).2 ha
    · intro a ha b hb' hab
      exact hb.1 hab
    · intro b hb'
      obtain ⟨a, ha⟩ := hb.2 b
      refine ⟨a, ?_, ha⟩
      apply (motionExtension_mem_carrier hF y₀ t a).1
      rw [ha]
      exact hb'
  · intro a ha
    exact motionExtension_det_pos hF hy₁ hy y₀ t a
  · intro a ha p hp
    exact motionExtension_periodic hF hy₁ hy y₀ t a p hp

end Construction

/-- Such a family gives a family of maps of the plasma, periodic in `y` with the period `L₁`. -/
theorem IsLocalMotion.exists_motion {vert : Bool} {L₀ L₁ H y₁ : ℝ} {F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hF : IsLocalMotion vert L₀ H y₁ F) (h₀ : 0 < L₀) (hy₁ : 0 < y₁) (hy : 2 * y₁ < L₁) (hH : 0 < H) (y₀ : ℝ) :
    ∃ Y, (straightLayer vert L₀ L₁ H).IsMotion Y ∧ ∀ t p, |p.2| < L₁ / 2 →
      Y t (place vert y₀ p) = place vert y₀ (F t p) ∧
      fderiv ℝ (Y t) (place vert y₀ p) = (axes vert).comp ((fderiv ℝ (F t) p).comp (coords vert)) := by
  have hL : 0 < L₁ := by linarith
  refine ⟨motionExtension vert L₁ y₀ F, ?_, ?_⟩
  · refine
      { smooth := ?_
        isPlasmaMap := ?_
        start := ?_ }
    · exact (motionExtension_contDiff hF hy₁ hy y₀).smoothUpTo _
    · intro t ht
      exact motionExtension_isPlasmaMap hF hy₁ hy y₀ t
    · intro a ha
      exact motionExtension_start (L₁ := L₁) hF y₀ a
  · intro t p hp
    exact ⟨motionExtension_place hL y₀ t p hp,
      motionExtension_fderiv hF hL y₀ t p hp⟩

end PlasmaEnergy
