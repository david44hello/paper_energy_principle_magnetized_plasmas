-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LemmaOne
public import PlasmaEnergy.Defs

public section

/-!
# The curl, and the magnetic energy
-/

open scoped ContDiff Gradient
open MeasureTheory Set Filter

namespace PlasmaEnergy

private theorem space_eq_sum_single (x : Space) :
    x = x 0 • EuclideanSpace.single 0 1
      + x 1 • EuclideanSpace.single 1 1
      + x 2 • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single, smul_eq_mul]

private theorem map_space_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Space →L[ℝ] E) (x : Space) :
    M x = x 0 • M (EuclideanSpace.single 0 1)
      + x 1 • M (EuclideanSpace.single 1 1)
      + x 2 • M (EuclideanSpace.single 2 1) := by
  calc
    M x = M (x 0 • EuclideanSpace.single 0 1
        + x 1 • EuclideanSpace.single 1 1
        + x 2 • EuclideanSpace.single 2 1) :=
      congrArg M (space_eq_sum_single x)
    _ = _ := by simp only [map_add, map_smul]

private theorem space_inner_coords (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  first
  | (change (∑ i : Fin 3, x i * y i) = _
     simp only [Fin.sum_univ_three] <;> ring)
  | (change (∑ i : Fin 3, y i * x i) = _
     simp only [Fin.sum_univ_three] <;> ring)
  | (simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring)

private theorem inner_cross_coords (w u v : Space) :
    inner ℝ w (cross u v) =
      w 0 * (u 1 * v 2 - u 2 * v 1)
        + w 1 * (u 2 * v 0 - u 0 * v 2)
        + w 2 * (u 0 * v 1 - u 1 * v 0) := by
  simp [space_inner_coords, cross]

/-- The curl as the antisymmetric part of the derivative. -/
theorem inner_curl_cross (F : Space → Space) (a u v : Space) :
    inner ℝ (curl F a) (cross u v) = inner ℝ (fderiv ℝ F a u) v - inner ℝ (fderiv ℝ F a v) u := by
  rw [map_space_expansion (fderiv ℝ F a) u,
    map_space_expansion (fderiv ℝ F a) v]
  simp [space_inner_coords, curl, cross, smul_eq_mul] <;> ring

/-- The determinant is the oriented volume of the images of the coordinate vectors. -/
private theorem det_eq_inner_cross_basis (M : Space →L[ℝ] Space) :
    M.det =
      inner ℝ (M (EuclideanSpace.single 0 1))
        (cross (M (EuclideanSpace.single 1 1)) (M (EuclideanSpace.single 2 1))) := by
  classical
  have hd : M.det =
      (Matrix.of fun i j : Fin 3 => M (EuclideanSpace.single j 1) i).det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
  rw [hd]
  simp only [Matrix.det_fin_three, Matrix.of_apply, inner_cross_coords]
  ring

/-- The triple product after a linear map. -/
theorem inner_cross_map (M : Space →L[ℝ] Space) (u v w : Space) :
    inner ℝ (M w) (cross (M u) (M v)) = M.det * inner ℝ w (cross u v) := by
  rw [det_eq_inner_cross_basis M,
    map_space_expansion M w,
    map_space_expansion M u,
    map_space_expansion M v]
  simp [space_inner_coords, cross, smul_eq_mul] <;> ring

/-- The triple product of three vectors in the kernel of a linear form that is not zero vanishes. -/
theorem inner_cross_eq_zero {ν : Space →L[ℝ] ℝ} (hν : ν ≠ 0) {u v w : Space} (hu : ν u = 0) (hv : ν v = 0)
    (hw : ν w = 0) : inner ℝ w (cross u v) = 0 := by
  classical
  have hn :
      ν (EuclideanSpace.single 0 1) ≠ 0 ∨
        ν (EuclideanSpace.single 1 1) ≠ 0 ∨
        ν (EuclideanSpace.single 2 1) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hν
    ext x
    rw [map_space_expansion ν x]
    simp [hh.1, hh.2.1, hh.2.2]
  rw [map_space_expansion ν u] at hu
  rw [map_space_expansion ν v] at hv
  rw [map_space_expansion ν w] at hw
  simp only [smul_eq_mul] at hu hv hw
  rcases hn with hn | hn | hn
  · have hz :
        ν (EuclideanSpace.single 0 1) * inner ℝ w (cross u v) = 0 := by
      rw [inner_cross_coords]
      linear_combination
        (w 2 * v 1 - w 1 * v 2) * hu
          + (w 1 * u 2 - w 2 * u 1) * hv
          + (u 1 * v 2 - u 2 * v 1) * hw
    exact (mul_eq_zero.mp hz).resolve_left hn
  · have hz :
        ν (EuclideanSpace.single 1 1) * inner ℝ w (cross u v) = 0 := by
      rw [inner_cross_coords]
      linear_combination
        (w 0 * v 2 - w 2 * v 0) * hu
          + (w 2 * u 0 - w 0 * u 2) * hv
          + (u 2 * v 0 - u 0 * v 2) * hw
    exact (mul_eq_zero.mp hz).resolve_left hn
  · have hz :
        ν (EuclideanSpace.single 2 1) * inner ℝ w (cross u v) = 0 := by
      rw [inner_cross_coords]
      linear_combination
        (w 1 * v 0 - w 0 * v 1) * hu
          + (w 0 * u 1 - w 1 * u 0) * hv
          + (u 0 * v 1 - u 1 * v 0) * hw
    exact (mul_eq_zero.mp hz).resolve_left hn

/-! ### Cut-off functions -/

/-- A smooth step from `0` for `s ≤ 1/2` to `1` for `s ≥ 1`. -/
private noncomputable def cutStep (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

private theorem contDiff_cutStep : ContDiff ℝ ∞ cutStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem cutStep_zero {s : ℝ} (h : s ≤ 1 / 2) : cutStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cutStep_one {s : ℝ} (h : 1 ≤ s) : cutStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cutStep_mem (s : ℝ) : 0 ≤ cutStep s ∧ cutStep s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem deriv_cutStep_of_gt {s : ℝ} (h : 1 < s) : deriv cutStep s = 0 := by
  have h1 : cutStep =ᶠ[nhds s] fun _ => 1 := by
    filter_upwards [lt_mem_nhds h] with r hr using cutStep_one hr.le
  rw [h1.deriv_eq, deriv_const]

private theorem deriv_cutStep_of_lt {s : ℝ} (h : s < 1 / 2) : deriv cutStep s = 0 := by
  have h1 : cutStep =ᶠ[nhds s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with r hr using cutStep_zero hr.le
  rw [h1.deriv_eq, deriv_const]

private theorem exists_deriv_cutStep_le : ∃ C, 0 ≤ C ∧ ∀ s, |deriv cutStep s| ≤ C := by
  have h1 : Continuous (deriv cutStep) := contDiff_cutStep.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 2 : ℝ) 1) h1.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases h2 : s ∈ Icc (1 / 2 : ℝ) 1
  · exact (hC s h2).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at h2
    rcases h2 with h2 | h2
    · rw [deriv_cutStep_of_lt h2, abs_zero]; exact le_max_right _ _
    · rw [deriv_cutStep_of_gt h2, abs_zero]; exact le_max_right _ _

/-- The cut-off function that vanishes near the walls `g_i = 0`. -/
private noncomputable def cutOff {ι : Type} [Fintype ι] (g : ι → Space → ℝ) (n : ℝ) (p : Space) : ℝ :=
  ∏ i, cutStep (n * g i p)

section cutOff

variable {ι : Type} [Fintype ι] {g : ι → Space → ℝ} {n : ℝ}

private theorem contDiff_cutOff (hg : ∀ i, ContDiff ℝ 1 (g i)) : ContDiff ℝ 1 (cutOff g n) :=
  contDiff_prod fun i _ => (contDiff_cutStep.of_le (by simp)).comp (contDiff_const.mul (hg i))

private theorem cutOff_zero {p : Space} {i : ι} (h : n * g i p ≤ 1 / 2) : cutOff g n p = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (cutStep_zero h)

private theorem cutOff_one {p : Space} (h : ∀ i, 1 ≤ n * g i p) : cutOff g n p = 1 :=
  Finset.prod_eq_one fun i _ => cutStep_one (h i)

private theorem cutOff_mem (p : Space) : |cutOff g n p| ≤ 1 := by
  rw [cutOff, abs_of_nonneg (Finset.prod_nonneg fun i _ => (cutStep_mem _).1)]
  exact Finset.prod_le_one₀ (fun i _ => (cutStep_mem _).1) fun i _ => (cutStep_mem _).2

/-- The derivative of the cut-off function in a direction that is nearly tangent to the walls is bounded, uniformly in
`n`, and vanishes away from the walls. -/
private theorem abs_fderiv_cutOff_le (hg : ∀ i, ContDiff ℝ 1 (g i)) {K B : ℝ} (hK : ∀ s, |deriv cutStep s| ≤ K)
    (hK0 : 0 ≤ K) (hB : 0 ≤ B) (hn : 0 ≤ n) {p v : Space} (hp : ∀ i, 0 < g i p)
    (hv : ∀ i, |fderiv ℝ (g i) p v| ≤ B * g i p) : |fderiv ℝ (cutOff g n) p v| ≤ ∑ _i : ι, K * B := by
  classical
  have h1 : ∀ i ∈ (Finset.univ : Finset ι), HasFDerivAt (fun q => cutStep (n * g i q))
      (deriv cutStep (n * g i p) • (n • fderiv ℝ (g i) p)) p := fun i _ =>
    HasDerivAt.comp_hasFDerivAt (h₂ := cutStep) (f := fun q => n * g i q) p
      ((contDiff_cutStep.differentiable (by simp)) (n * g i p)).hasDerivAt
      ((((hg i).differentiable (by simp)) p).hasFDerivAt.const_mul n)
  have h2 := HasFDerivAt.finsetProd h1
  have h3 : fderiv ℝ (cutOff g n) p = _ := h2.fderiv
  rw [h3, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [smul_apply, smul_eq_mul]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn]
  have h4 : |∏ j ∈ Finset.univ.erase i, cutStep (n * g j p)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (cutStep_mem _).1)]
    exact Finset.prod_le_one₀ (fun i _ => (cutStep_mem _).1) fun i _ => (cutStep_mem _).2
  have h5 : |deriv cutStep (n * g i p)| * (n * |fderiv ℝ (g i) p v|) ≤ K * B := by
    rcases lt_or_ge 1 (n * g i p) with h | h
    · rw [deriv_cutStep_of_gt h, abs_zero, zero_mul]; positivity
    · refine mul_le_mul (hK _) ?_ (by positivity) hK0
      calc n * |fderiv ℝ (g i) p v| ≤ n * (B * g i p) := mul_le_mul_of_nonneg_left (hv i) hn
        _ = B * (n * g i p) := by ring
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left h hB
        _ = B := mul_one _
  calc _ ≤ 1 * (K * B) := mul_le_mul h4 h5 (by positivity) zero_le_one
    _ = K * B := one_mul _

end cutOff

/-! ### The divergence of a vector product -/

private theorem fderiv_coord {a : Space → Space} {p : Space} (ha : DifferentiableAt ℝ a p) (i : Fin 3) :
    HasFDerivAt (fun q => a q i) ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).comp (fderiv ℝ a p)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp p ha.hasFDerivAt

private theorem fderiv_product_coord {G a c : Space → Space} {η : Space → ℝ} {p : Space} (hG : DifferentiableAt ℝ G p)
    (hη : DifferentiableAt ℝ η p) (ha : DifferentiableAt ℝ a p) (hc : DifferentiableAt ℝ c p) {i j k : Fin 3}
    (h : ∀ q, G q i = η q * (a q j * c q k - a q k * c q j)) (v : Space) :
    fderiv ℝ G p v i = fderiv ℝ η p v * (a p j * c p k - a p k * c p j) +
      η p * (fderiv ℝ a p v j * c p k + a p j * fderiv ℝ c p v k - fderiv ℝ a p v k * c p j - a p k * fderiv ℝ c p v j) := by
  have h1 := fderiv_coord hG i
  have h2 := hη.hasFDerivAt.mul (((fderiv_coord ha j).mul (fderiv_coord hc k)).sub
    ((fderiv_coord ha k).mul (fderiv_coord hc j)))
  have h3 : (fun q => G q i) = fun q => η q * (a q j * c q k - a q k * c q j) := funext h
  rw [h3] at h1
  have h4 := congrArg (fun L : Space →L[ℝ] ℝ => L v) (h1.unique h2)
  have h5 : fderiv ℝ G p v i = η p * ((a p j * fderiv ℝ c p v k + c p k * fderiv ℝ a p v j) -
      (a p k * fderiv ℝ c p v j + c p j * fderiv ℝ a p v k)) + (a p j * c p k - a p k * c p j) * fderiv ℝ η p v := h4
  rw [h5]
  ring

/-- The divergence of a vector field, written with the unit vectors. -/
private noncomputable def dvg (G : Space → Space) (p : Space) : ℝ := ∑ i : Fin 3, fderiv ℝ G p (EuclideanSpace.single i 1) i

private theorem dvg_cross {a c : Space → Space} {η : Space → ℝ} {p : Space}
    (hG : DifferentiableAt ℝ (fun q => η q • cross (a q) (c q)) p) (hη : DifferentiableAt ℝ η p)
    (ha : DifferentiableAt ℝ a p) (hc : DifferentiableAt ℝ c p) : dvg (fun q => η q • cross (a q) (c q)) p =
      η p * (inner ℝ (curl a p) (c p) - inner ℝ (a p) (curl c p)) + fderiv ℝ η p (cross (a p) (c p)) := by
  rw [dvg, Fin.sum_univ_three]
  rw [fderiv_product_coord hG hη ha hc (i := 0) (j := 1) (k := 2) (fun q => by simp [cross]),
    fderiv_product_coord hG hη ha hc (i := 1) (j := 2) (k := 0) (fun q => by simp [cross]),
    fderiv_product_coord hG hη ha hc (i := 2) (j := 0) (k := 1) (fun q => by simp [cross]),
    map_space_expansion (fderiv ℝ η p) (cross (a p) (c p)), space_inner_coords, space_inner_coords]
  simp [curl, cross]
  ring

private theorem continuous_dvg {G : Space → Space} (hG : ContDiff ℝ 1 G) : Continuous (dvg G) := by
  refine continuous_finset_sum _ fun i _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.comp
    ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- The integral of the divergence of a field with compact support is zero. -/
private theorem integral_dvg {G : Space → Space} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∫ p, dvg G p = 0 := by
  have key : ∀ i : Fin 3, Integrable (fun p => fderiv ℝ G p (EuclideanSpace.single i 1) i) ∧
      ∫ p, fderiv ℝ G p (EuclideanSpace.single i 1) i = 0 := by
    intro i
    have h1 : ContDiff ℝ 1 fun p => G p i := (contDiff_euclidean.1 hG) i
    have h2 : HasCompactSupport fun p => G p i := hc.comp_left (g := fun x : Space => x i) rfl
    have h3 : ∀ p v, fderiv ℝ (fun p => G p i) p v = fderiv ℝ G p v i := fun p v => by
      rw [(fderiv_coord ((hG.differentiable (by simp)) p) i).fderiv]; rfl
    have h4 : Integrable fun p => fderiv ℝ (fun p => G p i) p (EuclideanSpace.single i 1) :=
      ((h1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        ((h2.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl)
    have h5 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ : Space => (1 : ℝ))
      (g := fun p => G p i) (v := EuclideanSpace.single i 1) (by simp) (by simpa using h4)
      (by simpa using h1.continuous.integrable_of_hasCompactSupport h2) (fun _ _ => differentiableAt_const _)
      (fun x _ => (h1.differentiable (by simp)) x)
    simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, integral_zero, neg_zero] at h5
    simp only [h3] at h4 h5
    exact ⟨h4, h5⟩
  simp only [dvg]
  rw [integral_finset_sum _ fun i _ => (key i).1]
  exact Finset.sum_eq_zero fun i _ => (key i).2

private theorem inner_cross_assoc (u v w : Space) : inner ℝ u (cross v w) = inner ℝ (cross u v) w := by
  rw [inner_cross_coords, space_inner_coords]
  simp [cross]
  ring

private theorem continuousOn_curl {F : Space → Space} {s : Set Space} (h : ContinuousOn (fderiv ℝ F) s) :
    ContinuousOn (curl F) s := by
  have h1 : ∀ (v : Space) (i : Fin 3), ContinuousOn (fun p => fderiv ℝ F p v i) s := fun v i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.comp_continuousOn (h.clm_apply continuousOn_const)
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact (h1 _ 2).sub (h1 _ 1)
  · exact (h1 _ 0).sub (h1 _ 2)
  · exact (h1 _ 1).sub (h1 _ 0)

/-- The curl is symmetric for the integral over a compact region `D = {g_i ≥ 0 for all i}`, if one of the two fields has no
tangential component on the walls: its vector product with the gradient of `g_i` is at most a constant times `g_i`. The
other field needs only to be continuously differentiable inside and bounded together with its curl. -/
theorem integral_inner_curl_comm {ι : Type} [Fintype ι] {D : Set Space} (hD : IsCompact D) {g : ι → Space → ℝ}
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hgD : ∀ p, p ∈ D ↔ ∀ i, 0 ≤ g i p) (h0 : ∀ i, volume {p | p ∈ D ∧ g i p = 0} = 0)
    {a c : Space → Space} (ha : SmoothUpTo D a) (hc : ContDiffOn ℝ 1 c {p | ∀ i, 0 < g i p})
    (hb : ∃ M, ∀ p, (∀ i, 0 < g i p) → ‖c p‖ ≤ M ∧ ‖curl c p‖ ≤ M)
    (hw : ∃ C, ∀ i, ∀ p ∈ D, ‖cross (∇ (g i) p) (a p)‖ ≤ C * g i p) :
    ∫ p in D, inner ℝ (curl a p) (c p) = ∫ p in D, inner ℝ (a p) (curl c p) := by
  classical
  obtain ⟨M, hM⟩ := hb
  obtain ⟨C, hC⟩ := hw
  obtain ⟨K, hK0, hK⟩ := exists_deriv_cutStep_le
  set Do : Set Space := {p | ∀ i, 0 < g i p} with hDo
  have hoDo : IsOpen Do := by
    have : Do = ⋂ i, {p | 0 < g i p} := by ext p; simp [hDo]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hg i).continuous
  have hsub : Do ⊆ D := fun p hp => (hgD p).2 fun i => (hp i).le
  have hDae : (Do : Set Space) =ᵐ[volume] D := by
    refine hsub.eventuallyLE.antisymm (ae_le_set.2 ?_)
    refine measure_mono_null (t := ⋃ i, {p | p ∈ D ∧ g i p = 0}) ?_ (measure_iUnion_null h0)
    rintro p ⟨hp, hp'⟩
    have h1 : ∃ i, ¬0 < g i p := by
      by_contra h
      exact hp' fun i => by_contra fun hi => h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := h1
    exact mem_iUnion.2 ⟨i, hp, le_antisymm (not_lt.1 hi) ((hgD p).1 hp i)⟩
  have hfin : volume Do < ⊤ := (measure_mono hsub).trans_lt hD.measure_lt_top
  -- bounds and continuity
  have caD : ContinuousOn a D := ha.continuousOn
  have ccaD : ContinuousOn (curl a) D := continuousOn_curl ha.continuousOn_fderiv
  obtain ⟨A, hA⟩ := hD.exists_bound_of_continuousOn caD
  obtain ⟨A', hA'⟩ := hD.exists_bound_of_continuousOn ccaD
  have cc : ContinuousOn c Do := hc.continuousOn
  have ccc : ContinuousOn (curl c) Do := continuousOn_curl (hc.continuousOn_fderiv_of_isOpen hoDo (by simp))
  have int1 : IntegrableOn (fun p => inner ℝ (curl a p) (c p)) Do := by
    refine IntegrableOn.of_bound hfin (((ccaD.mono hsub).inner cc).aestronglyMeasurable hoDo.measurableSet) (A' * M) ?_
    filter_upwards [ae_restrict_mem hoDo.measurableSet] with p hp
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hA' p (hsub hp)) (hM p hp).1 (norm_nonneg _)
      ((norm_nonneg _).trans (hA' p (hsub hp))))
  have int2 : IntegrableOn (fun p => inner ℝ (a p) (curl c p)) Do := by
    refine IntegrableOn.of_bound hfin (((caD.mono hsub).inner ccc).aestronglyMeasurable hoDo.measurableSet) (A * M) ?_
    filter_upwards [ae_restrict_mem hoDo.measurableSet] with p hp
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hA p (hsub hp)) (hM p hp).2 (norm_nonneg _)
      ((norm_nonneg _).trans (hA p (hsub hp))))
  -- the fields with compact support
  let G : ℕ → Space → Space := fun n q => cutOff g n q • cross (a q) (c q)
  have hzero : ∀ (n : ℕ) (p : Space), p ∉ Do → G n =ᶠ[nhds p] fun _ => 0 := by
    intro n p hp
    have h1 : ∃ i, ¬0 < g i p := by simpa [hDo] using hp
    obtain ⟨i, hi⟩ := h1
    have h2 : (n : ℝ) * g i p < 1 / 2 := by
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (not_lt.1 hi)
      linarith
    filter_upwards [(continuous_const.mul (hg i).continuous).continuousAt.eventually (gt_mem_nhds h2)] with q hq
    show cutOff g n q • cross (a q) (c q) = 0
    rw [cutOff_zero hq.le, zero_smul]
  have hcross : ∀ p ∈ Do, ContDiffAt ℝ 1 (fun q => cross (a q) (c q)) p := by
    intro p hp
    have h1 := contDiffAt_euclidean.1 ((ha.contDiffAt (hsub hp)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    have h2 := contDiffAt_euclidean.1 (hc.contDiffAt (hoDo.mem_nhds hp))
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
    · exact ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
    · exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
  have hG : ∀ n, ContDiff ℝ 1 (G n) := fun n => contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ Do
    · exact (contDiff_cutOff hg).contDiffAt.smul (hcross p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero n p hp)
  have hGc : ∀ n, HasCompactSupport (G n) := fun n => HasCompactSupport.intro hD fun p hp =>
    (hzero n p fun h => hp (hsub h)).eq_of_nhds
  have hdvg : ∀ n, ∀ p ∈ Do, dvg (G n) p =
      cutOff g n p * (inner ℝ (curl a p) (c p) - inner ℝ (a p) (curl c p)) + fderiv ℝ (cutOff g n) p (cross (a p) (c p)) :=
    fun n p hp => dvg_cross (((hG n).differentiable (by simp)) p) (((contDiff_cutOff hg).differentiable (by simp)) p)
      (ha.differentiableAt (hsub hp)) ((hc.contDiffAt (hoDo.mem_nhds hp)).differentiableAt (by simp))
  have hint : ∀ n, ∫ p in Do, dvg (G n) p = 0 := fun n => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_]
    · exact integral_dvg (hG n) (hGc n)
    · simp only [dvg, (hzero n p hp).fderiv_eq]
      simp
  -- the limit
  have hC' : ∀ i, ∀ p ∈ Do, |fderiv ℝ (g i) p (cross (a p) (c p))| ≤ (max C 0 * max M 0) * g i p := by
    intro i p hp
    have h1 : fderiv ℝ (g i) p (cross (a p) (c p)) = inner ℝ (cross (∇ (g i) p) (a p)) (c p) := by
      rw [← inner_cross_assoc, inner_gradient_left]
    rw [h1]
    have h2 := hC i p (hsub hp)
    calc |inner ℝ (cross (∇ (g i) p) (a p)) (c p)| ≤ ‖cross (∇ (g i) p) (a p)‖ * ‖c p‖ := abs_real_inner_le_norm _ _
      _ ≤ (max C 0 * g i p) * max M 0 := by
          refine mul_le_mul (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp i).le))
            ((hM p hp).1.trans (le_max_left _ _)) (norm_nonneg _) (mul_nonneg (le_max_right _ _) (hp i).le)
      _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => ∫ p in Do, dvg (G n) p) atTop
      (nhds (∫ p in Do, (inner ℝ (curl a p) (c p) - inner ℝ (a p) (curl c p)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖inner ℝ (curl a p) (c p) - inner ℝ (a p) (curl c p)‖ + ∑ _i : ι, K * (max C 0 * max M 0))
      (fun n => (continuous_dvg (hG n)).aestronglyMeasurable)
      ((int1.sub int2).norm.add (integrableOn_const hfin.ne)) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem hoDo.measurableSet] with p hp
      rw [hdvg n p hp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (cutOff_mem p) (norm_nonneg _)).trans (one_mul _).le
      · exact abs_fderiv_cutOff_le hg hK hK0 (by positivity) (Nat.cast_nonneg n) hp fun i => hC' i p hp
    · filter_upwards [ae_restrict_mem hoDo.measurableSet] with p hp
      have h1 : ∀ i, ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) * g i p := fun i => by
        have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hp i)
        exact this.eventually_gt_atTop 1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.2 h1] with n hn
      rw [hdvg n p hp, cutOff_one fun i => (hn i).le]
      have h2 : cutOff g n =ᶠ[nhds p] fun _ => 1 := by
        have h3 : ∀ i, ∀ᶠ q in nhds p, 1 < (n : ℝ) * g i q := fun i =>
          (continuous_const.mul (hg i).continuous).continuousAt.eventually (lt_mem_nhds (hn i))
        filter_upwards [eventually_all.2 h3] with q hq using cutOff_one fun i => (hq i).le
      rw [h2.fderiv_eq]
      simp
  have hfinal : ∫ p in Do, (inner ℝ (curl a p) (c p) - inner ℝ (a p) (curl c p)) = 0 :=
    tendsto_nhds_unique hlim (by simp only [hint]; exact tendsto_const_nhds)
  rw [integral_sub int1 int2] at hfinal
  rw [← setIntegral_congr_set hDae, ← setIntegral_congr_set hDae]
  linarith

/-- Convexity bounds the change of internal energy below by the pressure work. -/
private theorem gas_energy_tangent (g : Gas) (hg : g.IsRegular)
    {ρ J s : ℝ} (hρ : 0 < ρ) (hJ : 0 < J) :
    -g.pressure (1 / ρ) s * (J - 1) ≤
      ρ * (g.energy (J / ρ) s - g.energy (1 / ρ) s) := by
  (
     have hV : 0 < 1 / ρ := one_div_pos.mpr hρ
     have hW : 0 < J / ρ := div_pos hJ hρ
     have hd : HasDerivAt (fun V : ℝ => g.energy V s)
         (-g.pressure (1 / ρ) s) (1 / ρ) := by
       have hpair : ContDiffAt ℝ 2
           (fun q : ℝ × ℝ => g.energy q.1 q.2) (1 / ρ, s) :=
         hg.contDiffOn.contDiffAt
           ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hV, mem_univ s⟩)
       have hdiff : DifferentiableAt ℝ (fun V : ℝ => g.energy V s) (1 / ρ) :=
         (hpair.differentiableAt (by simp)).comp (1 / ρ) (f := fun V' : ℝ => (V', s)) (by fun_prop)
       simpa only [Gas.pressure, neg_neg] using hdiff.hasDerivAt
     have ht :
         -g.pressure (1 / ρ) s * (J / ρ - 1 / ρ) ≤
           g.energy (J / ρ) s - g.energy (1 / ρ) s := by
       rcases lt_trichotomy (1 / ρ) (J / ρ) with hlt | heq | hgt
       · have hs := (hg.convexOn s).le_slope_of_hasDerivAt hV hW hlt hd
         rw [slope_def_field] at hs
         exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
       · rw [← heq]
         simp
       · have hs := (hg.convexOn s).slope_le_of_hasDerivAt hW hV hgt hd
         rw [slope_def_field] at hs
         have hs' := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
         nlinarith only [hs']
     have hm := mul_le_mul_of_nonneg_left ht hρ.le
     have hcancel :
         ρ * (-g.pressure (1 / ρ) s * (J / ρ - 1 / ρ)) =
           -g.pressure (1 / ρ) s * (J - 1) := by
       field_simp [ne_of_gt hρ] <;> ring
     rwa [hcancel] at hm)

/-- In a gas of uniform pressure and without gravity the potential energy changes by at least as much as the magnetic
energy. -/
theorem Plasma.IsEquilibrium.magneticEnergy_sub_le {P : Plasma} (hP : P.IsEquilibrium)
    (hb : Bornology.IsBounded P.region.cell) (hff : P.IsForceFree) {X : Space → Space} (hX : P.region.IsPlasmaMap X) :
    P.magneticEnergy X - P.magneticEnergy id ≤ P.energy X - P.energy id := by
  classical
  (
     rcases P.region.cell.eq_empty_or_nonempty with hcell | ⟨a0, ha0⟩
     · simp [Plasma.magneticEnergy, Plasma.energy, hcell]
     · let p0 : ℝ := P.pressure a0
       let j : Space → ℝ := fun a => (fderiv ℝ X a).det
       let m : (Space → Space) → Space → ℝ := fun Y a =>
         ‖fderiv ℝ Y a (P.field a)‖ ^ 2 / (2 * (fderiv ℝ Y a).det)
       have ha0G : a0 ∈ P.region.carrier := hP.region_regular.cell_subset ha0
       have hm (Y : Space → Space) (hY : P.region.IsPlasmaMap Y) :
           IntegrableOn (m Y) P.region.cell := by
         apply hP.region_regular.integrableOn_cell hb
         change ContinuousOn
           (fun a => ‖fderiv ℝ Y a (P.field a)‖ ^ 2 /
             (2 * (fderiv ℝ Y a).det)) P.region.carrier
         refine (((hY.smooth.continuousOn_fderiv.clm_apply
           hP.smooth_field.continuousOn).norm.pow 2).div
             (continuousOn_const.mul hY.continuousOn_det) ?_)
         intro a ha
         exact mul_ne_zero (by norm_num) (ne_of_gt (hY.det_pos a ha))
       have hmX : IntegrableOn (m X) P.region.cell := hm X hX
       have hmId : IntegrableOn (m id) P.region.cell :=
         hm id (Region.isPlasmaMap_id P.region)
       have hj : IntegrableOn j P.region.cell :=
         hP.region_regular.integrableOn_cell hb hX.continuousOn_det
       have hone : IntegrableOn (fun _ : Space => (1 : ℝ)) P.region.cell :=
         hP.region_regular.integrableOn_cell hb continuousOn_const
       have hjac : (∫ a in P.region.cell, j a) =
           ∫ _a in P.region.cell, (1 : ℝ) := by
         simpa [j] using
           (integral_comp_mul_det (f := fun _ : Space => (1 : ℝ))
             hP.region_regular hX (by
               intro a ha p hp
               rfl))
       have hcorr : IntegrableOn (fun a => p0 * (j a - 1)) P.region.cell :=
         (hj.sub hone).const_mul p0
       have hcorr0 : (∫ a in P.region.cell, p0 * (j a - 1)) = 0 := by
         rw [integral_const_mul, integral_sub hj hone, hjac, sub_self, mul_zero]
       have heX : IntegrableOn (P.energyDensity X) P.region.cell :=
         hP.region_regular.integrableOn_cell hb (hP.continuousOn_energyDensity hX)
       have heId : IntegrableOn (P.energyDensity id) P.region.cell :=
         hP.region_regular.integrableOn_cell hb
           (hP.continuousOn_energyDensity (Region.isPlasmaMap_id P.region))
       have hpoint (a : Space) (ha : a ∈ P.region.carrier) :
           m X a - m id a ≤
             (P.energyDensity X a - P.energyDensity id a) + p0 * (j a - 1) := by
         have ht := gas_energy_tangent P.gas hP.gas_regular
           (ρ := P.density a) (J := j a) (s := P.entropy a)
           (hP.density_pos a ha) (hX.det_pos a ha)
         rw [← hP.state a ha] at ht
         have hpressure : P.pressure a = p0 := hff.1 a ha a0 ha0G
         rw [hpressure] at ht
         have hpotential : P.potential (X a) = P.potential a :=
           hff.2 (X a) (hX.bijOn.1 ha) a ha
         have hex :
             P.energyDensity X a =
               P.density a * P.gas.energy (j a / P.density a) (P.entropy a)
                 + P.density a * P.potential a + m X a := by
           dsimp [Plasma.energyDensity, j, m]
           rw [hpotential]
         have hei :
             P.energyDensity id a =
               P.density a * P.gas.energy (1 / P.density a) (P.entropy a)
                 + P.density a * P.potential a + m id a := by
           simp [Plasma.energyDensity, m, ContinuousLinearMap.det]
         rw [hex, hei]
         nlinarith only [ht]
       change (∫ a in P.region.cell, m X a) - (∫ a in P.region.cell, m id a) ≤
         (∫ a in P.region.cell, P.energyDensity X a) -
           (∫ a in P.region.cell, P.energyDensity id a)
       rw [← integral_sub hmX hmId, ← integral_sub heX heId]
       calc
         _ ≤ ∫ a in P.region.cell,
             (P.energyDensity X a - P.energyDensity id a) + p0 * (j a - 1) := by
           apply integral_mono_ae (hmX.sub hmId) ((heX.sub heId).add hcorr)
           filter_upwards [ae_restrict_mem hP.region_regular.measurableSet_cell] with a ha
           exact hpoint a (hP.region_regular.cell_subset ha)
         _ = _ := by
           refine (integral_add (heX.sub heId) hcorr).trans ?_
           rw [hcorr0, add_zero]
           rfl)

/-- The magnetic energy after the map `X` is the integral of `|B|²/2` for the field `B` that `X` transports. -/
theorem Plasma.IsBalanced.magneticEnergy_eq {P : Plasma} (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.cell)
    (hper : P.region.periods = ⊥) {X : Space → Space} (hX : P.region.IsPlasmaMap X) {B : Space → Space}
    (hB : ContinuousOn B P.region.carrier)
    (h : ∀ a ∈ P.region.carrier, fderiv ℝ X a (P.field a) = (fderiv ℝ X a).det • B (X a)) :
    P.magneticEnergy X = ∫ a in P.region.carrier, ‖B a‖ ^ 2 / 2 := by
  have hcell : P.region.cell = P.region.carrier := by
    apply le_antisymm hP.region_regular.cell_subset
    intro a ha
    obtain ⟨p, hp, _⟩ := hP.region_regular.existsUnique_cell a ha
    have hp0 : p = 0 := by
      simpa [hper] using hp.1
    simpa [hp0] using hp.2
  unfold Plasma.magneticEnergy
  calc
    (∫ a in P.region.cell,
        ‖fderiv ℝ X a (P.field a)‖ ^ 2 / (2 * (fderiv ℝ X a).det)) =
        ∫ a in P.region.cell, (‖B (X a)‖ ^ 2 / 2) * (fderiv ℝ X a).det := by
      apply setIntegral_congr_fun hP.region_regular.measurableSet_cell
      intro a ha
      have haG : a ∈ P.region.carrier := hP.region_regular.cell_subset ha
      have hJ : 0 < (fderiv ℝ X a).det := hX.det_pos a haG
      change ‖fderiv ℝ X a (P.field a)‖ ^ 2 / (2 * (fderiv ℝ X a).det) =
        (‖B (X a)‖ ^ 2 / 2) * (fderiv ℝ X a).det
      rw [h a haG, norm_smul, Real.norm_eq_abs, abs_of_pos hJ]
      field_simp [ne_of_gt hJ] <;> ring
    _ = ∫ a in P.region.cell, ‖B a‖ ^ 2 / 2 := by
      exact integral_comp_mul_det (f := fun a => ‖B a‖ ^ 2 / 2)
        hP.region_regular hX (by
          intro a ha p hp
          have hp0 : p = 0 := by
            simpa [hper] using hp
          simp [hp0])
    _ = ∫ a in P.region.carrier, ‖B a‖ ^ 2 / 2 := by
      rw [hcell]

end PlasmaEnergy
