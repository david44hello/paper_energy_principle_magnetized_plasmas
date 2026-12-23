-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.FieldLines

public section

/-!
# The volume that the field lines through a piece of surface sweep out

The lines of a divergence-free field through a surface sweep out a tube, in which `da = dΨ dt`, where `dΨ` is the flux
through the surface and `t` is the parameter of the lines.
-/

open scoped ContDiff ENNReal
open MeasureTheory Set

namespace PlasmaEnergy

open FieldLines

variable {P : Plasma} {φ : ℝ → Space → Space}

/-- The flux of the field `F` through the surface `χ`, per unit area of its parameter plane: the absolute value of the
determinant of `∂₁χ`, `∂₂χ` and `F`. -/
@[expose] noncomputable def fluxDensity (χ : ℝ × ℝ → Space) (F : Space → Space) (y : ℝ × ℝ) : ℝ :=
  |(Matrix.of fun i j : Fin 3 => (![fderiv ℝ χ y (1, 0), fderiv ℝ χ y (0, 1), F (χ y)] j) i).det|

/-! ### The derivative of the map `(y, t) ↦ φ t (χ y)` -/

namespace Tube

/-- Three vectors in the kernel of a nonzero linear form are linearly dependent. -/
theorem det_eq_zero {ν : Space →L[ℝ] ℝ} (hν : ν ≠ 0) {u v w : Space} (hu : ν u = 0) (hv : ν v = 0) (hw : ν w = 0) :
    (Matrix.of fun i j : Fin 3 => (![u, v, w] j) i).det = 0 := by
  have key : ∀ a : Space, ν a = ∑ i : Fin 3, ν (EuclideanSpace.single i 1) * a i := by
    intro a
    have h1 : a = ∑ i : Fin 3, a i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Fin.sum_univ_three]
      fin_cases j <;> simp
    conv_lhs => rw [h1]
    simp [Fin.sum_univ_three, mul_comm]
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun i => ν (EuclideanSpace.single i 1), fun h => hν ?_, ?_⟩
  · ext a
    rw [key a]
    simp [fun i => congrFun h i]
  · ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← key]
    fin_cases j
    exacts [hu, hv, hw]

/-- The coordinates of space as a point of `(ℝ × ℝ) × ℝ`. -/
noncomputable def coord : Space →L[ℝ] (ℝ × ℝ) × ℝ :=
  ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)).prod (EuclideanSpace.proj 2)

theorem coord_apply (a : Space) : coord a = ((a 0, a 1), a 2) := by rfl

theorem coord_injective : Function.Injective coord := fun a b h => by
  simp only [coord_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1.1, h.1.2, h.2]

theorem coord_surjective : Function.Surjective coord := fun q => ⟨!₂[q.1.1, q.1.2, q.2], by simp [coord_apply]⟩

theorem measurableEmbedding_coord : MeasurableEmbedding coord :=
  coord.continuous.measurableEmbedding coord_injective

/-- The coordinates preserve the volume. -/
theorem measurePreserving_coord : MeasurePreserving coord := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := (volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id (volume : Measure ℝ))
  have h4 := (h3.comp Measure.measurePreserving_swap).comp (h2.comp h1)
  exact h4

/-- The derivative of a flow along the field: the flow carries the field into itself. -/
theorem fderiv_flow_field (hφ : IsFlowOn P P.region.carrier φ) {t : ℝ} {a : Space} (ha : a ∈ P.region.carrier)
    (hta : φ t a ∈ P.region.carrier) : fderiv ℝ (φ t) a (P.field a) = P.field (φ t a) := by
  have h1 : ContDiff ℝ 1 (φ t) := hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have h2 : HasDerivAt (fun s => φ s a) (P.field a) 0 := by
    have := hφ.hasDerivAt a 0 (by rwa [hφ.zero])
    rwa [hφ.zero] at this
  have h3 : HasDerivAt (fun s => φ t (φ s a)) (fderiv ℝ (φ t) a (P.field a)) 0 := by
    have h4 : HasFDerivAt (φ t) (fderiv ℝ (φ t) a) (φ 0 a) := by
      rw [hφ.zero]
      exact (h1.differentiable one_ne_zero a).hasFDerivAt
    exact h4.comp_hasDerivAt (0 : ℝ) h2
  have h5 : HasDerivAt (fun s => φ t (φ s a)) (P.field (φ t a)) 0 := by
    have h6 : (fun s => φ t (φ s a)) = fun s => φ (t + s) a := by
      ext1 s
      rw [hφ.add]
    rw [h6]
    have h7 : HasDerivAt (fun r => φ r a) (P.field (φ t a)) (t + 0) := by
      rw [add_zero]
      exact hφ.hasDerivAt a t hta
    exact h7.comp_const_add t 0
  exact h3.unique h5

/-- The derivative of `(y, t) ↦ φ t (χ y)` at `t = 0`: the pair `(v, r)` goes to `Dχ(y) v + r F(χ y)`. -/
noncomputable def frame (χ : ℝ × ℝ → Space) (F : Space → Space) (y : ℝ × ℝ) : (ℝ × ℝ) × ℝ →L[ℝ] Space :=
  (fderiv ℝ χ y).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (F (χ y))

theorem frame_apply (χ : ℝ × ℝ → Space) (F : Space → Space) (y v : ℝ × ℝ) (r : ℝ) :
    frame χ F y (v, r) = fderiv ℝ χ y v + r • F (χ y) := by
  simp [frame]

theorem abs_det_frame (χ : ℝ × ℝ → Space) (F : Space → Space) (y : ℝ × ℝ) :
    |((frame χ F y).comp coord).det| = fluxDensity χ F y := by
  have h0 : fderiv ℝ χ y (0, 0) = 0 := map_zero _
  rw [FieldFlow.det_eq, fluxDensity]
  congr 2
  ext i j
  fin_cases j <;> simp [coord_apply, frame_apply, h0]

/-- The derivative of `(y, t) ↦ φ t (χ y)`. -/
theorem hasFDerivAt_tube (hφ : IsFlowOn P P.region.carrier φ) {χ : ℝ × ℝ → Space} {y : ℝ × ℝ} {t : ℝ}
    (hχ : DifferentiableAt ℝ χ y) (hy : χ y ∈ P.region.carrier) (hty : φ t (χ y) ∈ P.region.carrier) :
    HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) ((fderiv ℝ (φ t) (χ y)).comp (frame χ P.field y)) (y, t) := by
  set Φ : ℝ × Space → Space := fun q => φ q.1 q.2 with hΦ
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (t, χ y)) (t, χ y) :=
    (hφ.contDiff.differentiable one_ne_zero (t, χ y)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => (q.2, χ q.1))
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod ((fderiv ℝ χ y).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
      (y, t) :=
    hasFDerivAt_snd.prodMk (HasFDerivAt.comp (y, t) (f := Prod.fst) hχ.hasFDerivAt hasFDerivAt_fst)
  have h3 := HasFDerivAt.comp (y, t) (f := fun q : (ℝ × ℝ) × ℝ => (q.2, χ q.1)) h1 h2
  have h4 : ∀ v, fderiv ℝ Φ (t, χ y) (0, v) = fderiv ℝ (φ t) (χ y) v := by
    intro v
    have h5 : HasFDerivAt (φ t) ((fderiv ℝ Φ (t, χ y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) (χ y) :=
      HasFDerivAt.comp (χ y) (f := fun a => (t, a)) h1 (hasFDerivAt_prodMk_right t (χ y))
    rw [h5.fderiv]
    simp
  have h6 : fderiv ℝ Φ (t, χ y) (1, 0) = fderiv ℝ (φ t) (χ y) (P.field (χ y)) := by
    rw [fderiv_flow_field hφ hy hty]
    have h7 : HasFDerivAt (fun r => φ r (χ y))
        ((fderiv ℝ Φ (t, χ y)).comp (ContinuousLinearMap.inl ℝ ℝ Space)) t :=
      HasFDerivAt.comp t (f := fun r => (r, χ y)) h1 (hasFDerivAt_prodMk_left t (χ y))
    have h8 := h7.hasDerivAt.unique (hφ.hasDerivAt (χ y) t hty)
    simpa using h8
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, r⟩ => ?_)
  have h9 : ((r, fderiv ℝ χ y v) : ℝ × Space) = r • (1, 0) + (0, fderiv ℝ χ y v) := by simp
  simp only [ContinuousLinearMap.comp_apply, frame_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  rw [h9, map_add, map_smul, h6, h4, map_add, map_smul, add_comm]

/-- The map `(y, t) ↦ φ t (χ y)` in the coordinates of space, with its derivative and the determinant of it. -/
theorem hasFDerivAt_coord (hφ : IsFlowOn P P.region.carrier φ) {χ : ℝ × ℝ → Space} {q : (ℝ × ℝ) × ℝ}
    (hχ : DifferentiableAt ℝ χ q.1) (hq : ∀ s ∈ uIcc 0 q.2, φ s (χ q.1) ∈ P.region.carrier) {a : Space}
    (ha : coord a = q) :
    HasFDerivAt (fun a => φ (coord a).2 (χ (coord a).1))
      ((fderiv ℝ (φ q.2) (χ q.1)).comp ((frame χ P.field q.1).comp coord)) a ∧
      |((fderiv ℝ (φ q.2) (χ q.1)).comp ((frame χ P.field q.1).comp coord)).det| = fluxDensity χ P.field q.1 := by
  subst ha
  have h0 : χ (coord a).1 ∈ P.region.carrier := by
    have := hq 0 left_mem_uIcc
    rwa [hφ.zero] at this
  refine ⟨?_, ?_⟩
  · exact HasFDerivAt.comp a (f := coord) (hasFDerivAt_tube hφ hχ h0 (hq _ right_mem_uIcc)) coord.hasFDerivAt
  · have h1 := hφ.det _ _ hq
    rw [← abs_det_frame]
    have h2 : ∀ A A' : Space →L[ℝ] Space, (A.comp A').det = A.det * A'.det := fun A A' =>
      LinearMap.det_comp (A : Space →ₗ[ℝ] Space) (A' : Space →ₗ[ℝ] Space)
    rw [h2, h1, one_mul]

theorem image_coord (g : (ℝ × ℝ) × ℝ → Space) (Ω : Set ((ℝ × ℝ) × ℝ)) :
    (fun a => g (coord a)) '' (coord ⁻¹' Ω) = g '' Ω := by
  rw [← image_preimage_eq Ω coord_surjective, preimage_image_preimage, image_image]

end Tube

/-- Two fields with the same component along the normal of the surface have the same flux through it. -/
theorem fluxDensity_congr {χ : ℝ × ℝ → Space} {F F' : Space → Space} {y : ℝ × ℝ} {ν : Space →L[ℝ] ℝ} (hν : ν ≠ 0)
    (hχ : ∀ v, ν (fderiv ℝ χ y v) = 0) (hF : ν (F' (χ y)) = ν (F (χ y))) :
    fluxDensity χ F' y = fluxDensity χ F y := by
  have h := Tube.det_eq_zero hν (hχ (1, 0)) (hχ (0, 1)) (w := F' (χ y) - F (χ y)) (by rw [map_sub, hF, sub_self])
  rw [fluxDensity, fluxDensity]
  congr 1
  rw [Matrix.det_fin_three] at h ⊢
  rw [Matrix.det_fin_three]
  simp at h ⊢
  linarith

/-- The flux through the surface vanishes where the field is tangent to it. -/
theorem fluxDensity_eq_zero {χ : ℝ × ℝ → Space} {F : Space → Space} {y : ℝ × ℝ} {ν : Space →L[ℝ] ℝ} (hν : ν ≠ 0)
    (hχ : ∀ v, ν (fderiv ℝ χ y v) = 0) (hF : ν (F (χ y)) = 0) : fluxDensity χ F y = 0 := by
  rw [fluxDensity, Tube.det_eq_zero hν (hχ (1, 0)) (hχ (0, 1)) hF, abs_zero]

/-- The change of variables `a = φ t (χ y)` in a tube of field lines that are met only once: `da = dΨ dt`. -/
theorem lintegral_tube (hφ : IsFlowOn P P.region.carrier φ) (hP : ContinuousOn P.field P.region.carrier)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {χ : ℝ × ℝ → Space} (hχ : ContDiffOn ℝ 1 χ V) {Ω : Set ((ℝ × ℝ) × ℝ)}
    (hΩ : MeasurableSet Ω) (hΩV : ∀ q ∈ Ω, q.1 ∈ V ∧ ∀ s ∈ uIcc 0 q.2, φ s (χ q.1) ∈ P.region.carrier)
    (hinj : InjOn (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) Ω) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a in (fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) '' Ω, f a =
      ∫⁻ q in Ω, ENNReal.ofReal (fluxDensity χ P.field q.1) * f (φ q.2 (χ q.1)) := by
  have hd := fun a (ha : a ∈ Tube.coord ⁻¹' Ω) => Tube.hasFDerivAt_coord hφ
    ((hχ.contDiffAt (hV.mem_nhds (hΩV _ ha).1)).differentiableAt one_ne_zero) (hΩV _ ha).2 rfl
  have hm : MeasurableSet (Tube.coord ⁻¹' Ω) := Tube.coord.continuous.measurable hΩ
  rw [← Tube.image_coord, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun a ha => (hd a ha).1.hasFDerivWithinAt)
    (fun a ha b hb h => Tube.coord_injective (hinj ha hb h)) f,
    ← Tube.measurePreserving_coord.setLIntegral_comp_preimage_emb Tube.measurableEmbedding_coord]
  refine setLIntegral_congr_fun hm fun a ha => ?_
  simp only
  rw [(hd a ha).2]

/-- The lines through a part of a surface where the field is tangent to the surface fill a set of volume zero. -/
theorem volume_tube_eq_zero (hφ : IsFlowOn P P.region.carrier φ) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {χ : ℝ × ℝ → Space} (hχ : ContDiffOn ℝ 1 χ V) {Ω : Set ((ℝ × ℝ) × ℝ)}
    (hΩV : ∀ q ∈ Ω, q.1 ∈ V ∧ ∀ s ∈ uIcc 0 q.2, φ s (χ q.1) ∈ P.region.carrier)
    (h0 : ∀ q ∈ Ω, fluxDensity χ P.field q.1 = 0) :
    volume ((fun q : (ℝ × ℝ) × ℝ => φ q.2 (χ q.1)) '' Ω) = 0 := by
  have hd := fun a (ha : a ∈ Tube.coord ⁻¹' Ω) => Tube.hasFDerivAt_coord hφ
    ((hχ.contDiffAt (hV.mem_nhds (hΩV _ ha).1)).differentiableAt one_ne_zero) (hΩV _ ha).2 rfl
  rw [← Tube.image_coord]
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun a ha => (hd a ha).1.hasFDerivWithinAt)
    fun a ha => abs_eq_zero.1 ((hd a ha).2.trans (h0 _ ha))

/-- The lines through a smooth curve fill a set of volume zero. -/
theorem volume_flow_curve_eq_zero (hφ : ContDiff ℝ 1 fun q : ℝ × Space => φ q.1 q.2) {e : ℝ → Space}
    (he : ContDiff ℝ 1 e) : volume (range fun q : ℝ × ℝ => φ q.1 (e q.2)) = 0 := by
  set g : Space → Space := fun a => φ (a 0) (e (a 1)) with hg
  have h0 : ContDiff ℝ 1 fun a : Space => a 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ 1 fun a : Space => a 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 1 g := hφ.comp (h0.prodMk (he.comp h1))
  have h3 : ∀ a, HasFDerivAt g (fderiv ℝ g a) a := fun a => (h2.differentiable one_ne_zero a).hasFDerivAt
  have h4 : ∀ a, fderiv ℝ g a (EuclideanSpace.single 2 1) = 0 := by
    intro a
    have h5 : HasDerivAt (fun r : ℝ => a + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add a
    have h6 : HasDerivAt (fun r : ℝ => g (a + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (fderiv ℝ g a (EuclideanSpace.single 2 1)) 0 := by
      have h7 : HasFDerivAt g (fderiv ℝ g a) (a + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
        simpa using h3 a
      exact h7.comp_hasDerivAt (0 : ℝ) h5
    have h8 : (fun r : ℝ => g (a + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = fun _ => g a := by
      ext1 r
      simp [hg]
    rw [h8] at h6
    exact h6.unique (hasDerivAt_const _ _)
  have h9 : volume (g '' univ) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun a _ => (h3 a).hasFDerivWithinAt) fun a _ => by
      rw [FieldFlow.det_eq]
      exact Matrix.det_eq_zero_of_column_eq_zero 2 fun i => by simp [h4]
  refine measure_mono_null ?_ h9
  rintro _ ⟨q, rfl⟩
  exact ⟨!₂[q.1, q.2, 0], mem_univ _, by simp [hg]⟩

end PlasmaEnergy
