-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Local
public import PlasmaEnergy.RibbonBijective

@[expose] public section

/-!
# Families of plane maps that respect a layer, and their ribbon maps
-/

open scoped ContDiff Topology
open Set

namespace PlasmaEnergy

/-- A family of plane maps that respects the layer and its period. The ratio of the prescribed change of volume and
the determinant is bounded on the whole plane. If the field is vertical, the maps are the identity
and `J = 1` near the plates. -/
structure IsPlaneFamily (vert : Bool) (L₀ H : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ) : Prop
    extends IsSheetFamily Ψ J where
  strip : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, height vert (Ψ c u) ∈ Icc 0 H ↔ height vert u ∈ Icc 0 H
  periodic : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, Ψ c (u + planePeriod vert L₀) = Ψ c u + planePeriod vert L₀
  periodic_jacobian : vert = false → ∀ l, J (l + L₀) = J l
  factor_le : ∃ C, ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, 1 + c * (J u.2 - 1) ≤ C * (fderiv ℝ (Ψ c) u).det
  edge : vert = true → ∃ r > 0, ∀ c ∈ Icc (0 : ℝ) 1, ∀ u : ℝ × ℝ, u.2 ≤ r ∨ H - r ≤ u.2 → Ψ c u = u ∧ J u.2 = 1

variable {vert : Bool} {L₀ H : ℝ} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ : ℝ}

private theorem localMotion_transition_facts :
    Real.smoothTransition 0 = 0 ∧
      ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Real.smoothTransition.zero
  · intro t
    constructor
    · first
      | exact Real.smoothTransition.nonneg t
      | exact Real.smoothTransition.nonneg
    · first
      | exact Real.smoothTransition.le_one t
      | exact Real.smoothTransition.le_one

private theorem localMotion_cutoff_mul_mem (hκ : IsCutoff κ χ y₀ y₁)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    τ * κ s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact mul_nonneg hτ.1 (hκ.core_mem s).1
  · calc
      τ * κ s ≤ 1 * κ s :=
        mul_le_mul_of_nonneg_right hτ.2 (hκ.core_mem s).1
      _ ≤ 1 := by simpa only [one_mul] using (hκ.core_mem s).2

private theorem localMotion_sheetSpacing_zero (hΨ : IsSheetFamily Ψ J)
    (v : ℝ × ℝ) :
    sheetSpacing Ψ J h 0 v = h v.1 := by
  have hc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hinv : Function.invFun (Ψ 0) v = v := by
    simpa only [hΨ.zero] using hΨ.invFun_apply hc v
  have hzero : Ψ 0 = id := funext hΨ.zero
  have hdet : (fderiv ℝ (Ψ 0) v).det = 1 := by
    rw [hzero]
    simp [det_plane]
  simp [sheetSpacing, hinv, hdet]

private theorem localMotion_sheetShift_zero (hΨ : IsSheetFamily Ψ J)
    (v : ℝ × ℝ) (s : ℝ) :
    sheetShift Ψ J h κ 0 v s = 0 := by
  simp [sheetShift, localMotion_sheetSpacing_zero (h := h) hΨ]

private theorem localMotion_ribbon_zero (hΨ : IsSheetFamily Ψ J)
    (hh0 : ∀ q, 0 < h q) (p : (ℝ × ℝ) × ℝ) :
    ribbon Ψ J h κ χ 0 p = p := by
  rcases p with ⟨u, y⟩
  have hcancel : y / h u.1 * h u.1 = y :=
    div_mul_cancel₀ y (ne_of_gt (hh0 u.1))
  simp only [ribbon, zero_mul, hΨ.zero,
    localMotion_sheetShift_zero (h := h) (κ := κ) hΨ,
    mul_zero, add_zero, hcancel]

private theorem localMotion_ribbon_outside (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₀ y₁) (hh0 : ∀ q, 0 < h q)
    (hhy : ∀ q, h q < y₀) (τ : ℝ) (u : ℝ × ℝ) (y : ℝ)
    (hy : y₁ ≤ |y|) :
    ribbon Ψ J h κ χ τ (u, y) = (u, y) := by
  have hbound : h u.1 ≤ |y| :=
    (le_of_lt ((hhy u.1).trans hκ.lt)).trans hy
  have hs : 1 ≤ |y / h u.1| := by
    rw [abs_div, abs_of_pos (hh0 u.1)]
    apply (le_div_iff₀ (hh0 u.1)).2
    simpa only [one_mul] using hbound
  have hk : κ (y / h u.1) = 0 := hκ.core_zero _ hs
  have hcancel : y / h u.1 * h u.1 = y :=
    div_mul_cancel₀ y (ne_of_gt (hh0 u.1))
  simp only [ribbon, hk, mul_zero, hΨ.zero, hcancel,
    hκ.outer_zero y hy, zero_mul, add_zero]

private theorem localMotion_h_periodic
    (hper : vert = true → ∀ q, h (q + L₀) = h q) (u : ℝ × ℝ) :
    h (u + planePeriod vert L₀).1 = h u.1 := by
  cases vert with
  | false => simp [planePeriod]
  | true => simpa [planePeriod] using hper rfl u.1

private theorem localMotion_jacobian_periodic
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (u : ℝ × ℝ) :
    J (u + planePeriod vert L₀).2 = J u.2 := by
  cases vert with
  | false => simpa [planePeriod] using hΨ.periodic_jacobian rfl u.2
  | true => simp [planePeriod]

/-- The derivative of a map commuting with a translation is periodic. -/
private theorem localMotion_fderiv_periodic
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (u : ℝ × ℝ) :
    fderiv ℝ (Ψ c) (u + planePeriod vert L₀) = fderiv ℝ (Ψ c) u := by
  have heq :
      (fun w : ℝ × ℝ => Ψ c (w + planePeriod vert L₀)) =
        (fun w : ℝ × ℝ => Ψ c w + planePeriod vert L₀) :=
    funext (hΨ.periodic c hc)
  have hd := congrArg
    (fun f : (ℝ × ℝ) → (ℝ × ℝ) => fderiv ℝ f u) heq
  simpa only [fderiv_comp_add_right, fderiv_add_const] using hd

private theorem localMotion_sheetSpacing_periodic
    (hΨ : IsPlaneFamily vert L₀ H Ψ J)
    (hper : vert = true → ∀ q, h (q + L₀) = h q)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    sheetSpacing Ψ J h c (v + planePeriod vert L₀) =
      sheetSpacing Ψ J h c v := by
  have hinv :
      Function.invFun (Ψ c) (v + planePeriod vert L₀) =
        Function.invFun (Ψ c) v + planePeriod vert L₀ := by
    apply (hΨ.bijective c hc).1
    rw [hΨ.toIsSheetFamily.apply_invFun hc, hΨ.periodic c hc,
      hΨ.toIsSheetFamily.apply_invFun hc]
  dsimp only [sheetSpacing]
  rw [hinv, localMotion_h_periodic hper,
    localMotion_jacobian_periodic hΨ, localMotion_fderiv_periodic hΨ hc]

private theorem localMotion_sheetShift_periodic
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hper : vert = true → ∀ q, h (q + L₀) = h q)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) (s : ℝ) :
    sheetShift Ψ J h κ τ (v + planePeriod vert L₀) s =
      sheetShift Ψ J h κ τ v s := by
  have hi :
      (fun r : ℝ =>
        sheetSpacing Ψ J h (τ * κ r) (v + planePeriod vert L₀) -
          h (v + planePeriod vert L₀).1) =
      (fun r : ℝ => sheetSpacing Ψ J h (τ * κ r) v - h v.1) := by
    funext r
    rw [localMotion_sheetSpacing_periodic hΨ hper
      (localMotion_cutoff_mul_mem hκ hτ r), localMotion_h_periodic hper]
  exact congrArg (fun f : ℝ → ℝ => ∫ r in (0 : ℝ)..s, f r) hi

private theorem localMotion_ribbon_periodic
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hper : vert = true → ∀ q, h (q + L₀) = h q)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u : ℝ × ℝ) (y : ℝ) :
    ribbon Ψ J h κ χ τ (u + planePeriod vert L₀, y) =
      ribbon Ψ J h κ χ τ (u, y) + (planePeriod vert L₀, 0) := by
  let p := planePeriod vert L₀
  let s := y / h u.1
  let v := Ψ (τ * κ s) u
  have hs : y / h (u + p).1 = s := by
    change y / h (u + planePeriod vert L₀).1 = y / h u.1
    rw [localMotion_h_periodic hper]
  have hv : Ψ (τ * κ s) (u + p) = v + p :=
    hΨ.periodic _ (localMotion_cutoff_mul_mem hκ hτ s) u
  have hvh : h (v + p).1 = h v.1 :=
    localMotion_h_periodic hper v
  have hvs : sheetShift Ψ J h κ τ (v + p) s =
      sheetShift Ψ J h κ τ v s :=
    localMotion_sheetShift_periodic hΨ hκ hper hτ v s
  dsimp only [ribbon]
  rw [hs, hv, hvh, hvs]
  exact Prod.ext rfl (add_zero _).symm

private theorem localMotion_edge_data
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hv : vert = true)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ}
    (hu : u.2 = 0 ∨ u.2 = H) :
    Ψ c u = u ∧ J u.2 = 1 := by
  rcases hΨ.edge hv with ⟨r, hr, hedge⟩
  apply hedge c hc u
  rcases hu with hu | hu
  · left
    rw [hu]
    exact le_of_lt hr
  · right
    rw [hu]
    linarith

/-- Near either held plate the plane map is the identity, so its derivative is the identity. -/
private theorem localMotion_fderiv_edge
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hv : vert = true)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ}
    (hu : u.2 = 0 ∨ u.2 = H) :
    fderiv ℝ (Ψ c) u = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rcases hΨ.edge hv with ⟨r, hr, hedge⟩
  have heq : Ψ c =ᶠ[𝓝 u] (id : (ℝ × ℝ) → (ℝ × ℝ)) := by
    rcases hu with hu | hu
    · have hlt : u.2 < r := by
        rw [hu]
        exact hr
      have hnear : ∀ᶠ v : ℝ × ℝ in 𝓝 u, v.2 < r :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds hlt
      filter_upwards [hnear] with v hv'
      exact (hedge c hc v (Or.inl hv'.le)).1
    · have hlt : H - r < u.2 := by
        rw [hu]
        linarith
      have hnear : ∀ᶠ v : ℝ × ℝ in 𝓝 u, H - r < v.2 :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds hlt
      filter_upwards [hnear] with v hv'
      exact (hedge c hc v (Or.inr hv'.le)).1
  simpa using (heq.fderiv_eq (𝕜 := ℝ))

private theorem localMotion_sheetSpacing_edge
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hv : vert = true)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ}
    (hu : u.2 = 0 ∨ u.2 = H) :
    sheetSpacing Ψ J h c u = h u.1 := by
  rcases localMotion_edge_data hΨ hv hc hu with ⟨hfixed, hJ⟩
  have hinv : Function.invFun (Ψ c) u = u := by
    simpa only [hfixed] using hΨ.toIsSheetFamily.invFun_apply hc u
  have hd := localMotion_fderiv_edge hΨ hv hc hu
  simp [sheetSpacing, hinv, hJ, hd, det_plane]

private theorem localMotion_sheetShift_edge
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hv : vert = true) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {u : ℝ × ℝ} (hu : u.2 = 0 ∨ u.2 = H) (s : ℝ) :
    sheetShift Ψ J h κ τ u s = 0 := by
  have hi (r : ℝ) :
      sheetSpacing Ψ J h (τ * κ r) u = h u.1 :=
    localMotion_sheetSpacing_edge hΨ hv (localMotion_cutoff_mul_mem hκ hτ r) hu
  simp [sheetShift, hi]

private theorem localMotion_ribbon_held
    (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh0 : ∀ q, 0 < h q) (hv : vert = true)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u : ℝ × ℝ) (y : ℝ)
    (hu : u.2 = 0 ∨ u.2 = H) :
    ribbon Ψ J h κ χ τ (u, y) = (u, y) := by
  have hfixed : Ψ (τ * κ (y / h u.1)) u = u :=
    (localMotion_edge_data hΨ hv
      (localMotion_cutoff_mul_mem hκ hτ (y / h u.1)) hu).1
  have hshift : sheetShift Ψ J h κ τ u (y / h u.1) = 0 :=
    localMotion_sheetShift_edge hΨ hκ hv hτ hu _
  have hcancel : y / h u.1 * h u.1 = y :=
    div_mul_cancel₀ y (ne_of_gt (hh0 u.1))
  simp only [ribbon, hfixed, hshift, mul_zero, add_zero, hcancel]

/-- The ribbon maps of such a family respect the layer. -/
theorem IsPlaneFamily.isLocalMotion (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hκ : IsCutoff κ χ y₀ y₁)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ q, 0 < h q) (hhy : ∀ q, h q < y₀) (hper : vert = true → ∀ q, h (q + L₀) = h q)
    (hsmall : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u y, |deriv χ y| * |outerShift Ψ J h κ τ u| < 1) :
    IsLocalMotion vert L₀ H y₁ fun t => ribbon Ψ J h κ χ (Real.smoothTransition t) := by
  have hτ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    localMotion_transition_facts.2 t
  refine
    { contDiff := contDiff_ribbon hΨ.toIsSheetFamily hκ hh hh0
      bijective := ?_
      det_pos := ?_
      start := ?_
      outside := ?_
      strip := ?_
      periodic := ?_
      held := ?_ }
  · intro t
    exact (ribbon_bijective hΨ.toIsSheetFamily hκ hh hh0 hhy
      (hτ t) (hsmall _ (hτ t))).1
  · intro t p
    exact (ribbon_bijective hΨ.toIsSheetFamily hκ hh hh0 hhy
      (hτ t) (hsmall _ (hτ t))).2 p
  · intro p
    rw [localMotion_transition_facts.1]
    exact localMotion_ribbon_zero hΨ.toIsSheetFamily hh0 p
  · intro t u y hy
    exact localMotion_ribbon_outside hΨ.toIsSheetFamily hκ hh0 hhy
      (Real.smoothTransition t) u y hy
  · intro t p
    change height vert
        (Ψ (Real.smoothTransition t * κ (p.2 / h p.1.1)) p.1) ∈ Icc 0 H ↔
      height vert p.1 ∈ Icc 0 H
    exact hΨ.strip _
      (localMotion_cutoff_mul_mem hκ (hτ t) (p.2 / h p.1.1)) p.1
  · intro t u y
    exact localMotion_ribbon_periodic hΨ hκ hper (hτ t) u y
  · intro hv t u y hu
    exact localMotion_ribbon_held hΨ hκ hh0 hv (hτ t) u y hu

end PlasmaEnergy
