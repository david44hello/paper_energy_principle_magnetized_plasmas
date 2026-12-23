-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Curl
public import PlasmaEnergy.FieldDerivative
public import PlasmaEnergy.ParameterIntegral

public section

/-!
# Conservation of helicity under ideal motion

Let `B₀ = ∇ × A`, and let `B` be the field that an admissible map transports. The difference `B - B₀` has a vector
potential `a` that has no tangential component on the walls, and `∫ A · (B - B₀) + ∫ a · B = 0`. This is the conservation of
helicity.
-/

open scoped ContDiff Topology
open MeasureTheory Set

namespace PlasmaEnergy

namespace FrozenPotential

/-! ### Maps of a compact region -/

section Maps

variable {G : Region} {X : Space → Space}

/-- Two functions that are smooth up to the walls and agree on the region have the same derivative on the region. -/
theorem fderiv_eq_of_eqOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hG : G.IsRegular) {f g : Space → F}
    (hf : SmoothUpTo G.carrier f) (hg : SmoothUpTo G.carrier g) (h : EqOn f g G.carrier) {p : Space}
    (hp : p ∈ G.carrier) : fderiv ℝ f p = fderiv ℝ g p := by
  have h2 : EqOn (fderiv ℝ f) (fderiv ℝ g) (interior G.carrier) := fun b hb =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [isOpen_interior.mem_nhds hb] with x hx using h (interior_subset hx))
  exact h2.of_subset_closure hf.continuousOn_fderiv hg.continuousOn_fderiv interior_subset
    hG.closure_interior.ge hp

/-- The derivative of a map as an invertible linear map. -/
theorem exists_equiv {p : Space} (hX : ContDiffAt ℝ ∞ X p) (hd : (fderiv ℝ X p).det ≠ 0) :
    ∃ e : Space ≃L[ℝ] Space, (e : Space →L[ℝ] Space) = fderiv ℝ X p ∧ HasStrictFDerivAt X (e : Space →L[ℝ] Space) p := by
  have h1 := (fderiv ℝ X p).coe_toContinuousLinearEquivOfDetNeZero hd
  refine ⟨(fderiv ℝ X p).toContinuousLinearEquivOfDetNeZero hd, h1, ?_⟩
  rw [h1]
  exact hX.hasStrictFDerivAt (by simp)

/-- A map of the plasma is one-to-one, smooth and has an invertible derivative on an open neighbourhood of a compact
region. -/
theorem exists_open (hc : IsCompact G.carrier) (hX : G.IsPlasmaMap X) :
    ∃ U, IsOpen U ∧ G.carrier ⊆ U ∧ InjOn X U ∧ ContDiffOn ℝ ∞ X U ∧ ∀ p ∈ U, (fderiv ℝ X p).det ≠ 0 := by
  obtain ⟨U₁, hU₁, hD₁, hs⟩ := hX.smooth
  have hloc : ∀ p ∈ G.carrier, ∃ u ∈ 𝓝 p, InjOn X u := fun p hp => by
    obtain ⟨e, -, he⟩ := exists_equiv (hX.smooth.contDiffAt hp) (hX.det_pos p hp).ne'
    exact ⟨_, he.toOpenPartialHomeomorph X |>.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source,
      (he.toOpenPartialHomeomorph X).injOn⟩
  obtain ⟨t, ht, hti⟩ := hX.bijOn.injOn.exists_mem_nhdsSet hc
    (fun p hp => (hX.smooth.contDiffAt hp).continuousAt) hloc
  obtain ⟨U₂, hU₂, hD₂, h2t⟩ := mem_nhdsSet_iff_exists.1 ht
  have hcd : ContinuousOn (fun p => (fderiv ℝ X p).det) U₁ :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hs.continuousOn_fderiv_of_isOpen hU₁ (by simp))
  have hU₃ : IsOpen (U₁ ∩ (fun p => (fderiv ℝ X p).det) ⁻¹' {0}ᶜ) :=
    hcd.isOpen_inter_preimage hU₁ isOpen_compl_singleton
  exact ⟨U₂ ∩ (U₁ ∩ (fun p => (fderiv ℝ X p).det) ⁻¹' {0}ᶜ), hU₂.inter hU₃,
    fun p hp => ⟨hD₂ hp, hD₁ hp, (hX.det_pos p hp).ne'⟩, hti.mono fun p hp => h2t hp.1,
    hs.mono fun p hp => hp.2.1, fun p hp => hp.2.2⟩

theorem mem_interior_iff (hc : IsCompact G.carrier) (hX : G.IsPlasmaMap X) {p : Space} (hp : p ∈ G.carrier) :
    X p ∈ interior G.carrier ↔ p ∈ interior G.carrier := by
  obtain ⟨U, hU, hDU, hinj, hs, hd⟩ := exists_open hc hX
  have hsp := hs.contDiffAt (hU.mem_nhds (hDU hp))
  simp only [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    filter_upwards [hsp.continuousAt.preimage_mem_nhds h, hU.mem_nhds (hDU hp)] with x hx hxU
    obtain ⟨y, hy, hyx⟩ := hX.bijOn.surjOn hx
    rwa [← hinj (hDU hy) hxU hyx]
  · intro h
    obtain ⟨e, -, he⟩ := exists_equiv hsp (hd p (hDU hp))
    rw [← he.map_nhds_eq_of_equiv, Filter.mem_map]
    filter_upwards [h] with x hx using hX.bijOn.mapsTo hx

/-- The inverse of a map of the plasma has a smooth extension to a neighbourhood of a compact region. -/
theorem exists_inverse (hc : IsCompact G.carrier) (hX : G.IsPlasmaMap X) :
    ∃ Z : Space → Space, SmoothUpTo G.carrier Z ∧ ∀ p ∈ G.carrier, Z (X p) = p ∧
      (∀ w, fderiv ℝ Z (X p) (fderiv ℝ X p w) = w) ∧ ∀ w, fderiv ℝ X p (fderiv ℝ Z (X p) w) = w := by
  obtain ⟨U, hU, hDU, hinj, hs, hd⟩ := exists_open hc hX
  let Z := Function.invFunOn X U
  have hZX : ∀ p ∈ U, Z (X p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hXZ : ∀ x ∈ X '' U, X (Z x) = x := fun x hx => Function.invFunOn_eq hx
  have hopen : IsOpen (X '' U) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, -, he⟩ := exists_equiv (hs.contDiffAt (hU.mem_nhds hp)) (hd p hp)
    rw [← he.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hU.mem_nhds hp)
  have hDV : G.carrier ⊆ X '' U := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hX.bijOn.surjOn hx
    exact ⟨p, hDU hp, rfl⟩
  have hsm : ContDiffOn ℝ ∞ Z (X '' U) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have hsp := hs.contDiffAt (hU.mem_nhds hp)
    obtain ⟨e, -, he⟩ := exists_equiv hsp (hd p hp)
    refine (hsp.to_localInverse he.hasFDerivAt (by simp)).congr_of_eventuallyEq ?_
    have h3 := (hsp.hasStrictFDerivAt' he.hasFDerivAt (by simp)).eventually_right_inverse
    have h4 : ∀ᶠ z in 𝓝 (X p), hsp.localInverse he.hasFDerivAt (by simp) z ∈ U := by
      refine (hsp.to_localInverse he.hasFDerivAt (by simp)).continuousAt.preimage_mem_nhds ?_
      rw [hsp.localInverse_apply_image he.hasFDerivAt (by simp)]
      exact hU.mem_nhds hp
    filter_upwards [h3, h4] with z hz hzU
    rw [← hZX _ hzU]
    exact congrArg Z hz.symm
  have hsZ : SmoothUpTo G.carrier Z := ⟨X '' U, hopen, hDV, hsm⟩
  refine ⟨Z, hsZ, fun p hp => ⟨hZX p (hDU hp), ?_⟩⟩
  have dX := ((hs.contDiffAt (hU.mem_nhds (hDU hp))).differentiableAt (by simp)).hasFDerivAt
  have dZ := (hsZ.differentiableAt (hX.bijOn.mapsTo hp)).hasFDerivAt
  constructor
  · intro w
    have h1 : HasFDerivAt (Z ∘ X) (ContinuousLinearMap.id ℝ Space) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds (hDU hp)] with y hy using hZX y hy)
    simpa using congrArg (fun M : Space →L[ℝ] Space => M w) ((dZ.comp p dX).unique h1)
  · intro w
    have h1 : HasFDerivAt (X ∘ Z) (ContinuousLinearMap.id ℝ Space) (X p) :=
      (hasFDerivAt_id (X p)).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds ⟨p, hDU hp, rfl⟩] with y hy using hXZ y hy)
    have dX' : HasFDerivAt X (fderiv ℝ X p) (Z (X p)) := by rwa [hZX p (hDU hp)]
    simpa using congrArg (fun M : Space →L[ℝ] Space => M w) ((dX'.comp (X p) dZ).unique h1)

end Maps

/-! ### Vectors and linear forms -/

/-- The linear form `v ↦ a · v` of a vector `a`. -/
@[expose] noncomputable def dual : Space →L[ℝ] (Space →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => innerSL ℝ a
      map_add' := fun a b => by ext v; simp
      map_smul' := fun r a => by ext v; simp }

theorem dual_apply (a v : Space) : dual a v = inner ℝ a v := rfl

/-- The vector of a linear form. -/
@[expose] noncomputable def vec : (Space →L[ℝ] ℝ) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ℓ => WithLp.toLp 2 fun i => ℓ (EuclideanSpace.single i 1)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }

theorem vec_apply (ℓ : Space →L[ℝ] ℝ) (i : Fin 3) : vec ℓ i = ℓ (EuclideanSpace.single i 1) := rfl

theorem inner_vec (ℓ : Space →L[ℝ] ℝ) (v : Space) : inner ℝ (vec ℓ) v = ℓ v := by
  have h : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, map_sum]
  simp only [PiLp.inner_apply, vec_apply, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- A vector is determined by its triple products. -/
theorem ext_cross {a b : Space} (h : ∀ u v, inner ℝ a (cross u v) = inner ℝ b (cross u v)) : a = b := by
  have h0 := h (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have h1 := h (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1)
  have h2 := h (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2
  ext i
  fin_cases i <;> simpa

/-! ### The pull-back of a vector potential -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Space → Space} {Z : E → Space} {x : E}

/-- The pull-back of the one-form `A · dx` by the map `Z`. -/
@[expose] noncomputable def pull (A : Space → Space) (Z : E → Space) (x : E) : E →L[ℝ] ℝ :=
  (dual (A (Z x))).comp (fderiv ℝ Z x)

theorem pull_apply (A : Space → Space) (Z : E → Space) (x u : E) :
    pull A Z x u = inner ℝ (A (Z x)) (fderiv ℝ Z x u) := rfl

theorem contDiffAt_pull (hA : ContDiff ℝ ∞ A) (hZ : ContDiffAt ℝ ∞ Z x) : ContDiffAt ℝ ∞ (pull A Z) x :=
  (dual.contDiff.contDiffAt.comp x (hA.contDiffAt.comp x hZ)).clm_comp (hZ.fderiv_right (by simp))

theorem fderiv_pull (hA : ContDiff ℝ ∞ A) (hZ : ContDiffAt ℝ ∞ Z x) (u v : E) :
    fderiv ℝ (pull A Z) x u v = inner ℝ (A (Z x)) (fderiv ℝ (fderiv ℝ Z) x u v)
      + inner ℝ (fderiv ℝ A (Z x) (fderiv ℝ Z x u)) (fderiv ℝ Z x v) := by
  have h1 : HasFDerivAt (fun y => dual (A (Z y))) (dual.comp ((fderiv ℝ A (Z x)).comp (fderiv ℝ Z x))) x :=
    dual.hasFDerivAt.comp x ((hA.differentiable (by simp) (Z x)).hasFDerivAt.comp x
      (hZ.differentiableAt (by simp)).hasFDerivAt)
  have h2 : HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) x) x :=
    ((hZ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h1.clm_comp h2).fderiv
  change fderiv ℝ (pull A Z) x = _ at h3
  rw [h3]
  simp [dual_apply]

/-- The antisymmetric part of the derivative of the pull-back is given by the curl of `A`. -/
theorem fderiv_pull_sub (hA : ContDiff ℝ ∞ A) (hZ : ContDiffAt ℝ ∞ Z x) (u v : E) :
    fderiv ℝ (pull A Z) x u v - fderiv ℝ (pull A Z) x v u =
      inner ℝ (curl A (Z x)) (cross (fderiv ℝ Z x u) (fderiv ℝ Z x v)) := by
  have h1 : fderiv ℝ (fderiv ℝ Z) x u v = fderiv ℝ (fderiv ℝ Z) x v u :=
    hZ.isSymmSndFDerivAt (by simp) u v
  rw [fderiv_pull hA hZ, fderiv_pull hA hZ, h1, inner_curl_cross]
  ring

end Pull

/-! ### The integral over the time of a motion -/

section Homotopy

variable {A : Space → Space} {F : Space × ℝ → Space}

/-- The integral `∫ A(F(p, t)) · ∂F/∂t dt` over `0 ≤ t ≤ 1`. -/
@[expose] noncomputable def chi (A : Space → Space) (F : Space × ℝ → Space) (p : Space) : ℝ :=
  ∫ t in (0 : ℝ)..1, pull A F (p, t) (0, 1)

theorem contDiff_pull_apply (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F) (w : Space × ℝ) :
    ContDiff ℝ ∞ fun q => pull A F q w :=
  (contDiff_iff_contDiffAt.2 fun _ => contDiffAt_pull hA hF.contDiffAt).clm_apply contDiff_const

theorem contDiff_chi (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (chi A F) :=
  ParameterIntegral.contDiff_integral (contDiff_pull_apply hA hF (0, 1)) 0 1

theorem fderiv_pull_apply (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F) (q u w : Space × ℝ) :
    fderiv ℝ (fun q => pull A F q w) q u = fderiv ℝ (pull A F) q u w := by
  have h1 : HasFDerivAt (pull A F) (fderiv ℝ (pull A F) q) q :=
    ((contDiffAt_pull hA hF.contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.clm_apply (hasFDerivAt_const w q)).fderiv
  rw [h2]
  simp

/-- The homotopy formula. -/
theorem fderiv_chi (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F) (p v : Space) :
    pull A F (p, 0) (v, 0) + fderiv ℝ (chi A F) p v - pull A F (p, 1) (v, 0) =
      ∫ t in (0 : ℝ)..1, inner ℝ (curl A (F (p, t)))
        (cross (fderiv ℝ F (p, t) (v, 0)) (fderiv ℝ F (p, t) (0, 1))) := by
  have hc : Continuous fun q => fderiv ℝ (pull A F) q :=
    (contDiff_iff_contDiffAt.2 fun _ => contDiffAt_pull hA hF.contDiffAt :
      ContDiff ℝ ∞ (pull A F)).continuous_fderiv (by simp)
  have hl : Continuous fun t : ℝ => ((p, t) : Space × ℝ) := by fun_prop
  have hc1 : Continuous fun t : ℝ => fderiv ℝ (pull A F) (p, t) (v, 0) (0, 1) :=
    ((hc.comp hl).clm_apply continuous_const).clm_apply continuous_const
  have hc2 : Continuous fun t : ℝ => fderiv ℝ (pull A F) (p, t) (0, 1) (v, 0) :=
    ((hc.comp hl).clm_apply continuous_const).clm_apply continuous_const
  have h1 : fderiv ℝ (chi A F) p v = ∫ t in (0 : ℝ)..1, fderiv ℝ (pull A F) (p, t) (v, 0) (0, 1) := by
    have hs := contDiff_pull_apply hA hF (0, 1)
    have h2 := (ParameterIntegral.hasFDerivAt_integral hs 0 1 p).fderiv
    change fderiv ℝ (chi A F) p = _ at h2
    have hi : IntervalIntegrable (fun t : ℝ => ParameterIntegral.partialDerivative (fun q => pull A F q (0, 1)) (p, t))
        volume 0 1 :=
      ((ParameterIntegral.contDiff_partialDerivative hs).continuous.comp hl).intervalIntegrable _ _
    rw [h2, ContinuousLinearMap.intervalIntegral_apply hi]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ParameterIntegral.partialDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact fderiv_pull_apply hA hF (p, t) (v, 0) (0, 1)
  have h2 : ∫ t in (0 : ℝ)..1, fderiv ℝ (pull A F) (p, t) (0, 1) (v, 0) =
      pull A F (p, 1) (v, 0) - pull A F (p, 0) (v, 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => pull A F (p, t) (v, 0)) (fun t _ => ?_) (hc2.intervalIntegrable _ _)
    have h3 := ((contDiff_pull_apply hA hF (v, 0)).differentiable (by simp) (p, t)).hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => ((p, t) : Space × ℝ)) (0, 1) t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    have h5 := h3.comp_hasDerivAt t h4
    rwa [fderiv_pull_apply hA hF] at h5
  have h3 : pull A F (p, 0) (v, 0) + fderiv ℝ (chi A F) p v - pull A F (p, 1) (v, 0) =
      fderiv ℝ (chi A F) p v - (pull A F (p, 1) (v, 0) - pull A F (p, 0) (v, 0)) := by ring
  rw [h3, ← h2, h1, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => fderiv_pull_sub hA hF.contDiffAt _ _

end Homotopy

/-! ### Extension of a motion -/

section Motion

variable {G : Region} {Y : ℝ → Space → Space} {F : Space × ℝ → Space}

/-- A function that is smooth near a compact set agrees near this set with a function that is smooth everywhere. -/
theorem exists_smooth_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) {f : E → Space} (hf : SmoothUpTo K f) :
    ∃ f' : E → Space, ContDiff ℝ ∞ f' ∧ ∀ a ∈ K, f' =ᶠ[𝓝 a] f := by
  obtain ⟨U, hU, hKU, hBU⟩ := hf
  obtain ⟨K₁, hK₁, h1, h1U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, h2, h2U⟩ := exists_compact_between hK₁ hU h1U
  obtain ⟨b, hb, -, hb0, hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK₁.isClosed h2
  have h0 : ∀ a ∉ K₂, b a = 0 := fun a ha => by
    by_contra h
    exact ha (interior_subset (hb0 ▸ Function.mem_support.2 h))
  refine ⟨fun a => b a • f a, contDiff_iff_contDiffAt.2 fun a => ?_, fun a ha => ?_⟩
  · by_cases ha : a ∈ U
    · exact hb.contDiffAt.smul (hBU.contDiffAt (hU.mem_nhds ha))
    · have : (fun a => b a • f a) =ᶠ[𝓝 a] fun _ => 0 := by
        filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun h => ha (h2U h)] with x hx
        rw [h0 x hx, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · filter_upwards [isOpen_interior.mem_nhds (h1 ha)] with x hx
    simp only [(hb1 x).1 (interior_subset hx), one_smul]

/-- A motion of a compact region has a smooth extension to all points and times. -/
theorem exists_extension (hc : IsCompact G.carrier) (hY : G.IsMotion Y) :
    ∃ F : Space × ℝ → Space, ContDiff ℝ ∞ F ∧
      ∀ p ∈ G.carrier, ∀ t ∈ Icc (0 : ℝ) 1, F =ᶠ[𝓝 (p, t)] fun q => Y q.2 q.1 := by
  have h1 : SmoothUpTo (G.carrier ×ˢ Icc (0 : ℝ) 1) fun q : Space × ℝ => Y q.2 q.1 := by
    obtain ⟨U, hU, hDU, hs⟩ := hY.smooth
    exact ⟨Prod.swap ⁻¹' U, hU.preimage continuous_swap, fun q hq => hDU ⟨hq.2, hq.1⟩,
      hs.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => hq⟩
  obtain ⟨F, hF, h2⟩ := exists_smooth_extension (hc.prod isCompact_Icc) h1
  exact ⟨F, hF, fun p hp t ht => h2 (p, t) ⟨hp, ht⟩⟩

theorem fderiv_extension {p : Space} {t : ℝ} (hF : ContDiff ℝ ∞ F) (h : F =ᶠ[𝓝 (p, t)] fun q => Y q.2 q.1)
    (v : Space) : fderiv ℝ F (p, t) (v, 0) = fderiv ℝ (Y t) p v := by
  have h1 : HasFDerivAt (fun y : Space => ((y, t) : Space × ℝ)) (ContinuousLinearMap.inl ℝ Space ℝ) p :=
    hasFDerivAt_prodMk_left p t
  have h2 := (hF.differentiable (by simp) (p, t)).hasFDerivAt.comp p h1
  have h3 : F ∘ (fun y : Space => ((y, t) : Space × ℝ)) =ᶠ[𝓝 p] Y t :=
    (h1.continuousAt.tendsto.eventually h).mono fun y hy => hy
  rw [← h3.fderiv_eq, h2.fderiv]
  simp

theorem hasDerivAt_time (hF : ContDiff ℝ ∞ F) (p : Space) (t : ℝ) :
    HasDerivAt (fun s => F (p, s)) (fderiv ℝ F (p, t) (0, 1)) t :=
  (hF.differentiable (by simp) (p, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))

/-- The points of the held walls do not move. -/
theorem time_deriv_held (hG : G.IsRegular) (hY : G.IsMotion Y) (hF : ContDiff ℝ ∞ F)
    (h : ∀ p ∈ G.carrier, ∀ t ∈ Icc (0 : ℝ) 1, F =ᶠ[𝓝 (p, t)] fun q => Y q.2 q.1) {p : Space} (hp : p ∈ G.held)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : fderiv ℝ F (p, t) (0, 1) = 0 := by
  have hpD : p ∈ G.carrier := hG.isClosed.frontier_subset (hG.held_subset hp)
  refine (hasDerivAt_time hF p t).unique ((hasDerivAt_const t p).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hs' := Ioo_subset_Icc_self hs
  exact (h p hpD s hs').self_of_nhds.trans ((hY.isPlasmaMap s hs').held p hp)

theorem integral_eq_zero {f : ℝ → ℝ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t = 0) : ∫ t in (0 : ℝ)..1, f t = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero h

end Motion

/-! ### The potential -/

section Potential

variable {A : Space → Space} {χ : Space → ℝ} {Z : Space → Space} {x : Space}

/-- The one-form of the potential: the pull-back of `A · dx + dχ` minus `A · dx`. -/
@[expose] noncomputable def form (A : Space → Space) (χ : Space → ℝ) (Z : Space → Space) (x : Space) : Space →L[ℝ] ℝ :=
  pull A Z x + fderiv ℝ (χ ∘ Z) x - pull A id x

theorem contDiffAt_form (hA : ContDiff ℝ ∞ A) (hχ : ContDiff ℝ ∞ χ) (hZ : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (form A χ Z) x :=
  ((contDiffAt_pull hA hZ).add ((hχ.contDiffAt.comp x hZ).fderiv_right (by simp))).sub
    (contDiffAt_pull hA contDiffAt_id)

/-- The potential. -/
@[expose] noncomputable def pot (A : Space → Space) (χ : Space → ℝ) (Z : Space → Space) (x : Space) : Space :=
  vec (form A χ Z x)

theorem smoothUpTo_pot (hA : ContDiff ℝ ∞ A) (hχ : ContDiff ℝ ∞ χ) {D : Set Space} (hZ : SmoothUpTo D Z) :
    SmoothUpTo D (pot A χ Z) := by
  obtain ⟨U, hU, hDU, hs⟩ := hZ
  exact ⟨U, hU, hDU, fun x hx => (vec.contDiff.contDiffAt.comp x
    (contDiffAt_form hA hχ (hs.contDiffAt (hU.mem_nhds hx)))).contDiffWithinAt⟩

theorem inner_curl_pot (hA : ContDiff ℝ ∞ A) (hχ : ContDiff ℝ ∞ χ) (hZ : ContDiffAt ℝ ∞ Z x) (u v : Space) :
    inner ℝ (curl (pot A χ Z) x) (cross u v) =
      inner ℝ (curl A (Z x)) (cross (fderiv ℝ Z x u) (fderiv ℝ Z x v)) - inner ℝ (curl A x) (cross u v) := by
  have hc : ContDiffAt ℝ ∞ (χ ∘ Z) x := hχ.contDiffAt.comp x hZ
  have d1 := ((contDiffAt_pull hA hZ).differentiableAt (by simp)).hasFDerivAt
  have d2 := ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d3 := ((contDiffAt_pull hA (contDiffAt_id (x := x))).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (form A χ Z) _ x := (d1.add d2).sub d3
  have h2 : fderiv ℝ (pot A χ Z) x = _ := (vec.hasFDerivAt.comp x h1).fderiv
  have h3 : fderiv ℝ (fderiv ℝ (χ ∘ Z)) x u v = fderiv ℝ (fderiv ℝ (χ ∘ Z)) x v u :=
    hc.isSymmSndFDerivAt (by simp) u v
  have h4 := fderiv_pull_sub hA hZ u v
  have h5 := fderiv_pull_sub hA (contDiffAt_id (x := x)) u v
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id] at h5
  rw [inner_curl_cross, h2]
  simp only [ContinuousLinearMap.comp_apply, inner_vec, add_apply, sub_apply]
  rw [← h4, ← h5, h3]
  ring

end Potential

end FrozenPotential

/-- A motion of a compact region carries the wall to the wall and the inner points to inner points. -/
theorem Region.IsMotion.mem_frontier_iff {G : Region} (hG : G.IsRegular) (hc : IsCompact G.carrier)
    {Y : ℝ → Space → Space} (hY : G.IsMotion Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : Space} (hp : p ∈ G.carrier) :
    Y t p ∈ frontier G.carrier ↔ p ∈ frontier G.carrier := by
  have hX := hY.isPlasmaMap t ht
  rw [hG.isClosed.frontier_eq, mem_sdiff, mem_sdiff, FrozenPotential.mem_interior_iff hc hX hp]
  exact ⟨fun h => ⟨hp, h.2⟩, fun h => ⟨hX.bijOn.mapsTo hp, h.2⟩⟩

/-- The function `g` describes a free wall `{g = 0}` of the region of the plasma: all motions keep the wall, the field is
tangent to it, the derivative of `g` does not vanish on it, and near most of its points the region contains all points
with `g = 0`. -/
@[expose] def Plasma.IsFreeWall (P : Plasma) (g : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧
  (∀ Y, P.region.IsMotion Y → ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ P.region.carrier, g (Y t p) = 0 ↔ g p = 0) ∧
  (∀ p ∈ P.region.carrier, g p = 0 → fderiv ℝ g p ≠ 0 ∧ fderiv ℝ g p (P.field p) = 0) ∧
  ∀ p ∈ P.region.carrier, g p = 0 →
    p ∈ closure {q | q ∈ P.region.carrier ∧ g q = 0 ∧ ∀ᶠ x in 𝓝 q, g x = 0 → x ∈ P.region.carrier}

namespace FrozenPotential

/-! ### Free walls -/

section Walls

variable {P : Plasma} {Y : ℝ → Space → Space} {F : Space × ℝ → Space} {g : Space → ℝ}

/-- A motion maps the tangent plane of a free wall to the tangent plane at the image point. -/
theorem tangent_iff (hg : P.IsFreeWall g) (hY : P.region.IsMotion Y) {q : Space} (hq : q ∈ P.region.carrier)
    (hgq : g q = 0) (hn : ∀ᶠ x in 𝓝 q, g x = 0 → x ∈ P.region.carrier) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : Space) :
    fderiv ℝ g (Y t q) (fderiv ℝ (Y t) q v) = 0 ↔ fderiv ℝ g q v = 0 := by
  obtain ⟨hs, hm, hd, -⟩ := hg
  have hYt := hY.isPlasmaMap t ht
  have hYq := hYt.bijOn.mapsTo hq
  have hgY : g (Y t q) = 0 := (hm Y hY t ht q hq).2 hgq
  obtain ⟨e, he, heY⟩ := exists_equiv (hYt.smooth.contDiffAt hq) (hYt.det_pos q hq).ne'
  have d1 : HasStrictFDerivAt g (fderiv ℝ g q) q := hs.contDiffAt.hasStrictFDerivAt (by simp)
  have d2 : HasStrictFDerivAt (g ∘ Y t) ((fderiv ℝ g (Y t q)).comp (e : Space →L[ℝ] Space)) q :=
    (hs.contDiffAt.hasStrictFDerivAt (by simp)).comp q heY
  have hext : IsLocalExtrOn (g ∘ Y t) {x | g x = g q} q := by
    refine Or.inl ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with x hx hxD
    have hgx : g x = 0 := hx.trans hgq
    simp only [Function.comp_apply]
    rw [hgY, (hm Y hY t ht x (hxD hgx)).2 hgx]
  obtain ⟨a, b, hab, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d d1 d2
  have h' : ∀ w, a * fderiv ℝ g q w + b * fderiv ℝ g (Y t q) (fderiv ℝ (Y t) q w) = 0 := fun w => by
    have := congrArg (fun M : Space →L[ℝ] ℝ => M w) h
    rw [← he]
    simpa using this
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
    refine (hd q hq hgq).1 (ContinuousLinearMap.ext fun w => ?_)
    simpa [ha] using h' w
  have ha : a ≠ 0 := by
    rintro rfl
    refine (hd _ hYq hgY).1 (ContinuousLinearMap.ext fun w => ?_)
    have h1 := h' (e.symm w)
    rw [← he] at h1
    simpa [hb] using h1
  constructor
  · intro h0
    have := h' v
    rw [h0] at this
    simpa [ha] using this
  · intro h0
    have := h' v
    rw [h0] at this
    simpa [hb] using this

/-- The velocity is tangent to a free wall. -/
theorem time_deriv_wall (hg : P.IsFreeWall g) (hY : P.region.IsMotion Y) (hF : ContDiff ℝ ∞ F)
    (h : ∀ p ∈ P.region.carrier, ∀ t ∈ Icc (0 : ℝ) 1, F =ᶠ[𝓝 (p, t)] fun q => Y q.2 q.1) {p : Space}
    (hp : p ∈ P.region.carrier) (hgp : g p = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ g (F (p, t)) (fderiv ℝ F (p, t) (0, 1)) = 0 := by
  refine ((hg.1.differentiable (by simp) (F (p, t))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hF p t)).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hs' := Ioo_subset_Icc_self hs
  have h1 : F (p, s) = Y s p := (h p hp s hs').self_of_nhds
  simp only [Function.comp_apply, h1]
  exact (hg.2.1 Y hY s hs' p hp).2 hgp

/-- A linear form vanishes on the kernel of another linear form that is not zero if and only if it is a multiple of it. -/
theorem forall_ker_iff {ν : Space →L[ℝ] ℝ} (hν : ν ≠ 0) (a : Space) :
    (∀ v, ν v = 0 → inner ℝ a v = 0) ↔
      ∀ v, inner ℝ a v * ν (vec ν) = ν v * inner ℝ a (vec ν) := by
  have h1 : ν (vec ν) ≠ 0 := by
    rw [← inner_vec, Ne, inner_self_eq_zero]
    intro h0
    refine hν (ContinuousLinearMap.ext fun v => ?_)
    rw [← inner_vec, h0]
    simp
  constructor
  · intro h v
    have h2 := h (ν (vec ν) • v - ν v • vec ν) (by simp; ring)
    rw [inner_sub_right, inner_smul_right, inner_smul_right] at h2
    linarith
  · intro h v hv
    have h2 := h v
    rw [hv, zero_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right h1

/-- If a field that is continuous on the region has no tangential component at the images of the points near which the wall
belongs to the region, it has no tangential component at any point of the wall. -/
theorem forall_wall (hg : P.IsFreeWall g) {X : Space → Space} (hX : P.region.IsAdmissible X) {a : Space → Space}
    (ha : ContinuousOn a P.region.carrier)
    (h : ∀ q ∈ P.region.carrier, g q = 0 → (∀ᶠ x in 𝓝 q, g x = 0 → x ∈ P.region.carrier) →
      ∀ v, fderiv ℝ g (X q) v = 0 → inner ℝ (a (X q)) v = 0) :
    ∀ p ∈ P.region.carrier, g p = 0 → ∀ v, fderiv ℝ g p v = 0 → inner ℝ (a p) v = 0 := by
  intro p hp hgp
  obtain ⟨hs, hm, hd, hcl⟩ := hg
  obtain ⟨hXm, Y, hY, hYX⟩ := hX
  have hgX : ∀ q ∈ P.region.carrier, (g (X q) = 0 ↔ g q = 0) := fun q hq => by
    rw [← hYX q hq]
    exact hm Y hY 1 ⟨zero_le_one, le_rfl⟩ q hq
  obtain ⟨q, hq, rfl⟩ := hXm.bijOn.surjOn hp
  have hgq := (hgX q hq).1 hgp
  rw [forall_ker_iff (hd _ hp hgp).1]
  intro v
  have cX := hXm.smooth.continuousOn
  have ca : ContinuousOn (fun q => a (X q)) P.region.carrier := ha.comp cX hXm.bijOn.mapsTo
  have cg : ContinuousOn (fun q => fderiv ℝ g (X q)) P.region.carrier :=
    (hs.continuous_fderiv (by simp)).comp_continuousOn cX
  have cv : ContinuousOn (fun q => vec (fderiv ℝ g (X q))) P.region.carrier := vec.continuous.comp_continuousOn cg
  have c1 : ContinuousOn (fun q => inner ℝ (a (X q)) v * fderiv ℝ g (X q) (vec (fderiv ℝ g (X q)))) P.region.carrier :=
    (ca.inner continuousOn_const).mul (cg.clm_apply cv)
  have c2 : ContinuousOn (fun q => fderiv ℝ g (X q) v * inner ℝ (a (X q)) (vec (fderiv ℝ g (X q)))) P.region.carrier :=
    (cg.clm_apply continuousOn_const).mul (ca.inner cv)
  let S : Set Space :=
    {q | q ∈ P.region.carrier ∧ g q = 0 ∧ ∀ᶠ x in 𝓝 q, g x = 0 → x ∈ P.region.carrier}
  have hSD : S ⊆ P.region.carrier := fun q hq => hq.1
  have h3 : EqOn (fun q => inner ℝ (a (X q)) v * fderiv ℝ g (X q) (vec (fderiv ℝ g (X q))))
      (fun q => fderiv ℝ g (X q) v * inner ℝ (a (X q)) (vec (fderiv ℝ g (X q)))) S := fun q hq =>
    (forall_ker_iff (hd _ (hXm.bijOn.mapsTo hq.1) ((hgX q hq.1).2 hq.2.1)).1 _).1 (h q hq.1 hq.2.1 hq.2.2) v
  exact h3.of_subset_closure (t := P.region.carrier ∩ closure S) (c1.mono inter_subset_left)
    (c2.mono inter_subset_left) (fun q hq => ⟨hSD hq, subset_closure hq⟩) inter_subset_right ⟨hq, hcl q hq hgq⟩

end Walls

/-! ### The one-form of the potential along the motion -/

section Final

variable {P : Plasma} {A X Z : Space → Space} {Y : ℝ → Space → Space} {F : Space × ℝ → Space}

/-- The potential at the image point, applied to the image of a vector. -/
theorem inner_pot (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F) {D : Set Space} (hZ : SmoothUpTo D Z) {p : Space}
    (hp : X p ∈ D) (hZX : Z (X p) = p) (hdZ : ∀ w, fderiv ℝ Z (X p) (fderiv ℝ X p w) = w) (v : Space) :
    inner ℝ (pot A (chi A F) Z (X p)) (fderiv ℝ X p v) =
      inner ℝ (A p) v + fderiv ℝ (chi A F) p v - inner ℝ (A (X p)) (fderiv ℝ X p v) := by
  have h1 : fderiv ℝ (chi A F ∘ Z) (X p) = (fderiv ℝ (chi A F) (Z (X p))).comp (fderiv ℝ Z (X p)) :=
    fderiv_comp _ ((contDiff_chi hA hF).differentiable (by simp) _) (hZ.differentiableAt hp)
  rw [pot, inner_vec, form, h1]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, pull_apply, hdZ, hZX, fderiv_id,
    ContinuousLinearMap.id_apply, id]

/-- The potential at the image point as an integral along the motion. -/
theorem inner_pot_eq_integral (hG : P.region.IsRegular) (hA : ContDiff ℝ ∞ A) (hXm : P.region.IsPlasmaMap X)
    (hY : P.region.IsMotion Y) (hYX : ∀ a ∈ P.region.carrier, Y 1 a = X a) (hF : ContDiff ℝ ∞ F)
    (h : ∀ p ∈ P.region.carrier, ∀ t ∈ Icc (0 : ℝ) 1, F =ᶠ[𝓝 (p, t)] fun q => Y q.2 q.1)
    (hZ : SmoothUpTo P.region.carrier Z) {p : Space} (hp : p ∈ P.region.carrier) (hZX : Z (X p) = p)
    (hdZ : ∀ w, fderiv ℝ Z (X p) (fderiv ℝ X p w) = w) (v : Space) :
    inner ℝ (pot A (chi A F) Z (X p)) (fderiv ℝ X p v) = ∫ t in (0 : ℝ)..1, inner ℝ (curl A (F (p, t)))
        (cross (fderiv ℝ F (p, t) (v, 0)) (fderiv ℝ F (p, t) (0, 1))) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have d0 : fderiv ℝ (Y 0) p = ContinuousLinearMap.id ℝ Space := by
    rw [fderiv_eq_of_eqOn hG (hY.isPlasmaMap 0 h0).smooth (contDiff_id.smoothUpTo _) (fun a ha => hY.start a ha) hp,
      fderiv_id]
  have d1 : fderiv ℝ (Y 1) p = fderiv ℝ X p :=
    fderiv_eq_of_eqOn hG (hY.isPlasmaMap 1 h1).smooth hXm.smooth (fun a ha => hYX a ha) hp
  have e0 : F (p, 0) = p := (h p hp 0 h0).self_of_nhds.trans (hY.start p hp)
  have e1 : F (p, 1) = X p := (h p hp 1 h1).self_of_nhds.trans (hYX p hp)
  rw [inner_pot hA hF hZ (hXm.bijOn.mapsTo hp) hZX hdZ, ← fderiv_chi hA hF, pull_apply, pull_apply,
    fderiv_extension hF (h p hp 0 h0), fderiv_extension hF (h p hp 1 h1), d0, d1, e0, e1]
  rfl

/-- In a region without periods the cell is the whole region. -/
theorem cell_eq_carrier {G : Region} (hG : G.IsRegular) (hper : G.periods = ⊥) : G.cell = G.carrier := by
  refine hG.cell_subset.antisymm fun a ha => ?_
  obtain ⟨p, ⟨hp, hap⟩, -⟩ := hG.existsUnique_cell a ha
  rw [hper, AddSubgroup.mem_bot] at hp
  rwa [hp, add_zero] at hap

end Final

end FrozenPotential

/-- The change of the field under an admissible map of a compact region has a vector potential that vanishes on the held
walls and has no tangential component on the free walls. The last statement is the conservation of helicity. -/
theorem exists_frozen_potential {P : Plasma} (hP : P.IsBalanced) (hper : P.region.periods = ⊥)
    (hc : IsCompact P.region.carrier) {A : Space → Space} (hA : ContDiff ℝ ∞ A)
    (hAB : ∀ p ∈ P.region.carrier, curl A p = P.field p) {X : Space → Space} (hX : P.region.IsAdmissible X) :
    ∃ a : Space → Space, SmoothUpTo P.region.carrier a ∧
      (∀ p ∈ P.region.carrier,
        fderiv ℝ X p (P.field p) = (fderiv ℝ X p).det • (P.field (X p) + curl a (X p))) ∧
      (∀ p ∈ P.region.held, a p = 0) ∧
      (∀ g, P.IsFreeWall g → ∀ p ∈ P.region.carrier, g p = 0 → ∀ v, fderiv ℝ g p v = 0 → inner ℝ (a p) v = 0) ∧
      (∫ p in P.region.carrier, inner ℝ (A p) (curl a p)) +
        (∫ p in P.region.carrier, inner ℝ (a p) (P.field p + curl a p)) = 0 := by
  have hG := hP.region_regular
  obtain ⟨hXm, Y, hY, hYX⟩ := id hX
  obtain ⟨F, hF, hFY⟩ := FrozenPotential.exists_extension hc hY
  obtain ⟨Z, hZ, hZX⟩ := FrozenPotential.exists_inverse hc hXm
  have hχ := FrozenPotential.contDiff_chi hA hF
  have hint := fun p hp v => FrozenPotential.inner_pot_eq_integral hG hA hXm hY hYX hF hFY hZ (p := p) hp
    (hZX p hp).1 (hZX p hp).2.1 v
  have hval := fun p hp v => FrozenPotential.inner_pot (A := A) (X := X) hA hF hZ (p := p) (hXm.bijOn.mapsTo hp)
    (hZX p hp).1 (hZX p hp).2.1 v
  let a := FrozenPotential.pot A (FrozenPotential.chi A F) Z
  have ha : SmoothUpTo P.region.carrier a := FrozenPotential.smoothUpTo_pot hA hχ hZ
  have hB : ∀ p ∈ P.region.carrier,
      fderiv ℝ X p (P.field p) = (fderiv ℝ X p).det • (P.field (X p) + curl a (X p)) := by
    intro p hp
    have hXp := hXm.bijOn.mapsTo hp
    obtain ⟨h1, h2, h3⟩ := hZX p hp
    refine FrozenPotential.ext_cross fun u v => ?_
    have h4 := FrozenPotential.inner_curl_pot hA hχ (hZ.contDiffAt hXp) u v
    have h5 := inner_cross_map (fderiv ℝ X p) (fderiv ℝ Z (X p) u) (fderiv ℝ Z (X p) v) (P.field p)
    rw [h3, h3] at h5
    rw [h1, hAB p hp, hAB _ hXp] at h4
    rw [h5, inner_smul_left, inner_add_left, h4]
    simp
  refine ⟨a, ha, hB, ?_, ?_, ?_⟩
  · intro p hp
    have hpD : p ∈ P.region.carrier := hG.isClosed.frontier_subset (hG.held_subset hp)
    have h1 : ∀ w, inner ℝ (a (X p)) w = 0 := fun w => by
      rw [← (hZX p hpD).2.2 w]
      refine (hint p hpD _).trans (FrozenPotential.integral_eq_zero fun t ht => ?_)
      rw [FrozenPotential.time_deriv_held hG hY hF hFY hp ht]
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hXm.held p hp] at h1
    exact inner_self_eq_zero.1 (h1 (a p))
  · intro g hg
    refine FrozenPotential.forall_wall hg hX ha.continuousOn fun q hq hgq hn w hw => ?_
    obtain ⟨u, rfl⟩ : ∃ u, fderiv ℝ X q u = w := ⟨_, (hZX q hq).2.2 w⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← hYX q hq, ← FrozenPotential.fderiv_eq_of_eqOn hG (hY.isPlasmaMap 1 h1).smooth hXm.smooth hYX hq,
      FrozenPotential.tangent_iff hg hY hq hgq hn h1] at hw
    refine (hint q hq _).trans (FrozenPotential.integral_eq_zero fun t ht => ?_)
    have ht' := Ioo_subset_Icc_self ht
    have hv := FrozenPotential.time_deriv_wall hg hY hF hFY hq hgq ht
    have hFq : F (q, t) = Y t q := (hFY q hq t ht').self_of_nhds
    have hYq := (hY.isPlasmaMap t ht').bijOn.mapsTo hq
    have hgY : g (Y t q) = 0 := (hg.2.1 Y hY t ht' q hq).2 hgq
    rw [hFq] at hv ⊢
    rw [hAB _ hYq]
    refine inner_cross_eq_zero (hg.2.2.1 _ hYq hgY).1 ?_ hv (hg.2.2.1 _ hYq hgY).2
    rw [FrozenPotential.fderiv_extension hF (hFY q hq t ht')]
    exact (FrozenPotential.tangent_iff hg hY hq hgq hn ht' _).2 hw
  · have hcell := FrozenPotential.cell_eq_carrier hG hper
    have hb : Bornology.IsBounded P.region.cell := hcell ▸ hc.isBounded
    have cA : ContinuousOn A P.region.carrier := hA.continuous.continuousOn
    have ca : ContinuousOn a P.region.carrier := ha.continuousOn
    have cB := hP.smooth_field.continuousOn
    have cda : ContinuousOn (curl a) P.region.carrier := by
      have h1 : ∀ i j : Fin 3, ContinuousOn (fun p => fderiv ℝ a p (EuclideanSpace.single i 1) j) P.region.carrier :=
        fun i j => (EuclideanSpace.proj j).continuous.comp_continuousOn
          (ha.continuousOn_fderiv.clm_apply continuousOn_const)
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      fin_cases i
      · exact (h1 1 2).sub (h1 2 1)
      · exact (h1 2 0).sub (h1 0 2)
      · exact (h1 0 1).sub (h1 1 0)
    have hin : ∀ {u v : Space → Space}, ContinuousOn u P.region.carrier → ContinuousOn v P.region.carrier →
        IntegrableOn (fun p => inner ℝ (u p) (v p)) P.region.carrier := fun hu hv =>
      (hu.inner hv).integrableOn_compact hc
    have hχ0 : ∫ p in P.region.carrier, fderiv ℝ (FrozenPotential.chi A F) p (P.field p) = 0 := by
      have h1 := integral_fderiv_field_eq_zero hP hb (hχ.smoothUpTo _) (fun p _ q hq => by
        rw [hper, AddSubgroup.mem_bot] at hq
        rw [hq, add_zero]) (fun p hp => FrozenPotential.integral_eq_zero fun t ht => by
        rw [FrozenPotential.pull_apply, FrozenPotential.time_deriv_held hG hY hF hFY hp ht, inner_zero_right])
      rwa [hcell] at h1
    have hcv := integral_comp_mul_det hG hXm (f := fun p => inner ℝ (A p + a p) (P.field p + curl a p))
      (fun p _ q hq => by
        rw [hper, AddSubgroup.mem_bot] at hq
        rw [hq, add_zero])
    rw [hcell] at hcv
    have h2 : ∫ p in P.region.carrier,
        inner ℝ (A (X p) + a (X p)) (P.field (X p) + curl a (X p)) * (fderiv ℝ X p).det =
        ∫ p in P.region.carrier, (inner ℝ (A p) (P.field p) + fderiv ℝ (FrozenPotential.chi A F) p (P.field p)) := by
      refine setIntegral_congr_fun hG.measurableSet_carrier fun p hp => ?_
      have h3 := hval p hp (P.field p)
      rw [mul_comm, ← real_inner_smul_right, ← hB p hp, inner_add_left]
      change _ + inner ℝ (FrozenPotential.pot A (FrozenPotential.chi A F) Z (X p)) _ = _
      rw [h3]
      ring
    have i1 : IntegrableOn (fun p => fderiv ℝ (FrozenPotential.chi A F) p (P.field p)) P.region.carrier :=
      (((hχ.continuous_fderiv (by simp)).continuousOn).clm_apply cB).integrableOn_compact hc
    rw [h2, integral_add (hin cA cB) i1, hχ0, add_zero] at hcv
    have h4 : ∫ p in P.region.carrier, inner ℝ (A p + a p) (P.field p + curl a p) =
        (∫ p in P.region.carrier, inner ℝ (A p) (P.field p)) + (∫ p in P.region.carrier, inner ℝ (A p) (curl a p)) +
          ∫ p in P.region.carrier, inner ℝ (a p) (P.field p + curl a p) := by
      have i2 : IntegrableOn (fun p => inner ℝ (A p) (P.field p) + inner ℝ (A p) (curl a p)) P.region.carrier :=
        (hin cA cB).add (hin cA cda)
      have i3 : IntegrableOn (fun p => inner ℝ (a p) (P.field p + curl a p)) P.region.carrier :=
        hin ca (cB.add cda)
      rw [← integral_add (hin cA cB) (hin cA cda), ← integral_add i2 i3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [inner_add_left, inner_add_right]
      ring
    linarith

end PlasmaEnergy
