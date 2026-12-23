-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.TheoremThree

public section

/-!
# Theorem 3 with maps that are the identity near the upper plate

The motion that Theorem 3 constructs for a horizontal field keeps the height of all points near the plates. If its time is
made to depend on the height there, it becomes the identity near the upper plate, and the energy density of every state
is still the energy density of one of the old states.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace CutMotion

/-! ### A local family whose time depends on the height -/

section time

variable {F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {θ : ℝ → ℝ} {s₀ s₁ s₂ : ℝ}

/-- The family `F` with the time `t θ(q)`, where `q` is the height. -/
noncomputable def cutTime (θ : ℝ → ℝ) (F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (t : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  F (t * θ p.1.1) p

theorem contDiff_cutTime (hF : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => F p.1 p.2) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => cutTime θ F p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => θ p.2.1.1 := hθ.comp (by fun_prop)
  exact hF.comp ((contDiff_fst.mul h1).prodMk contDiff_snd)

theorem contDiff_slice (hF : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => F p.1 p.2) (t : ℝ) : ContDiff ℝ ∞ (F t) :=
  hF.comp ((contDiff_const (c := t)).prodMk contDiff_id)

/-- In directions that keep the height the derivative does not see the change of the time. -/
theorem fderiv_cutTime_apply (hF : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => F p.1 p.2) (hθ : ContDiff ℝ ∞ θ) (t : ℝ)
    (p : (ℝ × ℝ) × ℝ) {w : (ℝ × ℝ) × ℝ} (hw : w.1.1 = 0) :
    fderiv ℝ (cutTime θ F t) p w = fderiv ℝ (F (t * θ p.1.1)) p w := by
  have h1 := (((contDiff_slice (contDiff_cutTime hF hθ) t).differentiable (by simp)) p).hasFDerivAt.hasLineDerivAt w
  have h2 := (((contDiff_slice hF (t * θ p.1.1)).differentiable (by simp)) p).hasFDerivAt.hasLineDerivAt w
  refine h1.unique ?_
  have h3 : (fun r : ℝ => cutTime θ F t (p + r • w)) = fun r : ℝ => F (t * θ p.1.1) (p + r • w) := by
    funext r
    simp [cutTime, hw]
  unfold HasLineDerivAt at h2 ⊢
  rw [h3]
  exact h2

/-- If a map keeps the height near a point, its derivative keeps the height. -/
theorem fderiv_height {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {p : (ℝ × ℝ) × ℝ} (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ x in 𝓝 p, (f x).1.1 = x.1.1) (w : (ℝ × ℝ) × ℝ) : (fderiv ℝ f p w).1.1 = w.1.1 := by
  let π : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have h1 : HasFDerivAt (fun x => π (f x)) (π.comp (fderiv ℝ f p)) p := π.hasFDerivAt.comp p hf.hasFDerivAt
  have h2 : HasFDerivAt (fun x => π (f x)) π p := π.hasFDerivAt.congr_of_eventuallyEq h
  exact congrArg (fun T : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => T w) (h1.unique h2)

/-- For linear maps that keep the height the determinant does not depend on the image of the vertical axis. -/
theorem det_eq_of_height {A B : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)} (hA : ∀ w, (A w).1.1 = w.1.1)
    (hB : ∀ w, (B w).1.1 = w.1.1) (h1 : A ((0, 1), 0) = B ((0, 1), 0)) (h2 : A ((0, 0), 1) = B ((0, 0), 1)) :
    A.det = B.det := by
  rw [det_plane_real, det_plane_real, h1, h2]
  simp [hA, hB]

theorem det_cutTime (hF : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => F p.1 p.2) (hθ : ContDiff ℝ ∞ θ)
    (hz : ∀ t p, s₀ < p.1.1 → (F t p).1.1 = p.1.1) (hs : s₀ < s₁) (hθ1 : ∀ q ≤ s₁, θ q = 1) (t : ℝ)
    (p : (ℝ × ℝ) × ℝ) : (fderiv ℝ (cutTime θ F t) p).det = (fderiv ℝ (F (t * θ p.1.1)) p).det := by
  have hc : Continuous fun x : (ℝ × ℝ) × ℝ => x.1.1 := by fun_prop
  rcases lt_or_ge p.1.1 s₁ with h | h
  · have h1 : cutTime θ F t =ᶠ[𝓝 p] F t := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with x hx
      rw [cutTime, hθ1 _ (le_of_lt hx), mul_one]
    rw [h1.fderiv_eq, hθ1 _ h.le, mul_one]
  · have h1 : ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 p, s₀ < x.1.1 := (isOpen_lt continuous_const hc).mem_nhds (hs.trans_le h)
    refine det_eq_of_height ?_ ?_ (fderiv_cutTime_apply hF hθ t p rfl) (fderiv_cutTime_apply hF hθ t p rfl)
    · exact fderiv_height ((contDiff_slice (contDiff_cutTime hF hθ) t).differentiable (by simp) p)
        (h1.mono fun x hx => hz _ x hx)
    · exact fderiv_height ((contDiff_slice hF _).differentiable (by simp) p) (h1.mono fun x hx => hz _ x hx)

/-- If the family keeps the height above `s₀` and the time is only changed there, the new family respects the layer. -/
theorem isLocalMotion_cutTime {L₀ H y₁ : ℝ} (hF : IsLocalMotion false L₀ H y₁ F) (hθ : ContDiff ℝ ∞ θ)
    (hz : ∀ t p, s₀ < p.1.1 ∨ s₀ < (F t p).1.1 → (F t p).1.1 = p.1.1) (hs : s₀ < s₁) (hθ1 : ∀ q ≤ s₁, θ q = 1) :
    IsLocalMotion false L₀ H y₁ (cutTime θ F) := by
  have hlow : ∀ t p, ¬s₀ < (F t p).1.1 → θ p.1.1 = 1 := by
    intro t p h
    refine hθ1 _ (le_trans (le_of_not_gt fun h1 => h ?_) hs.le)
    rwa [hz t p (Or.inl h1)]
  refine
    { contDiff := contDiff_cutTime hF.contDiff hθ
      bijective := fun t => ⟨fun p p' h => ?_, fun v => ?_⟩
      det_pos := fun t p => ?_
      start := fun p => ?_
      outside := fun t u y hy => hF.outside _ u y hy
      strip := fun t p => hF.strip _ p
      periodic := fun t u y => ?_
      held := fun h => absurd h (by simp) }
  · simp only [cutTime] at h
    by_cases h1 : s₀ < (F (t * θ p.1.1) p).1.1
    · have h2 := hz _ _ (Or.inr h1)
      have h3 := hz _ _ (Or.inr (h ▸ h1))
      rw [← h, h2] at h3
      rw [← h3] at h
      exact (hF.bijective _).1 h
    · have h2 := hlow _ _ h1
      have h3 := hlow _ _ (h ▸ h1)
      rw [h2, h3] at h
      exact (hF.bijective _).1 h
  · by_cases h1 : s₀ < v.1.1
    · obtain ⟨p, hp⟩ := (hF.bijective (t * θ v.1.1)).2 v
      have h2 := hz _ p (Or.inr (hp ▸ h1))
      rw [hp] at h2
      exact ⟨p, by rw [cutTime, ← h2, hp]⟩
    · obtain ⟨p, hp⟩ := (hF.bijective t).2 v
      have h2 := hlow t p (hp ▸ h1)
      exact ⟨p, by rw [cutTime, h2, mul_one, hp]⟩
  · rw [det_cutTime hF.contDiff hθ (fun t p h => hz t p (Or.inl h)) hs hθ1]
    exact hF.det_pos _ _
  · rw [cutTime, zero_mul, hF.start]
  · have h1 : (u + planePeriod false L₀).1 = u.1 := by simp [planePeriod]
    simp only [cutTime, h1]
    exact hF.periodic _ u y

/-- The energy density of the new family is that of the old one at another time. -/
theorem localW_cutTime (P : Plasma) (y₀ : ℝ) (hF : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => F p.1 p.2)
    (hθ : ContDiff ℝ ∞ θ) (hz : ∀ t p, s₀ < p.1.1 → (F t p).1.1 = p.1.1) (hs : s₀ < s₁) (hθ1 : ∀ q ≤ s₁, θ q = 1)
    (t : ℝ) (p : (ℝ × ℝ) × ℝ) : localW P false y₀ (cutTime θ F t) p = localW P false y₀ (F (t * θ p.1.1)) p := by
  simp only [localW]
  rw [fderiv_cutTime_apply hF hθ t p rfl, det_cutTime hF hθ hz hs hθ1]
  rfl

/-- A smooth function that is `1` below `s₁` and `0` above `s₂`. -/
theorem exists_step (hs : s₁ < s₂) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q ≤ s₁, θ q = 1) ∧ ∀ q, s₂ ≤ q → θ q = 0 := by
  have h : 0 < s₂ - s₁ := sub_pos.2 hs
  refine ⟨fun q => Real.smoothTransition ((s₂ - q) / (s₂ - s₁)), ?_, fun q hq => ?_, fun q hq => ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div h).2 (by linarith))
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le)

end time

/-! ### Plane maps that keep the height near the upper plate -/

/-- A map that respects all layers with a height of at least `b` keeps the height above `b`. -/
theorem height_eq_of_strip {f : ℝ × ℝ → ℝ × ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ b' ≥ b, ∀ u, (f u).1 ∈ Icc 0 b' ↔ u.1 ∈ Icc 0 b') {u : ℝ × ℝ} (hu : b < u.1 ∨ b < (f u).1) :
    (f u).1 = u.1 := by
  rcases hu with hu | hu
  · have h1 := (h u.1 hu.le u).2 ⟨hb.trans hu.le, le_rfl⟩
    have h2 := (h (max b (f u).1) (le_max_left _ _) u).1 ⟨h1.1, le_max_right _ _⟩
    refine le_antisymm h1.2 (not_lt.1 fun h3 => ?_)
    exact absurd h2.2 (not_le.2 (max_lt hu h3))
  · have h1 := (h (f u).1 hu.le u).1 ⟨hb.trans hu.le, le_rfl⟩
    have h2 := (h (max b u.1) (le_max_left _ _) u).2 ⟨h1.1, le_max_right _ _⟩
    refine le_antisymm (not_lt.1 fun h3 => ?_) h1.2
    exact absurd h2.2 (not_le.2 (max_lt hu h3))

open HorizontalCurve in
/-- The family of plane maps of Theorem 3 can be chosen such that it keeps the height near the upper plate. -/
theorem exists_plane_family {P : Plasma} {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (hH : 0 < H) (hP : P.IsEquilibrium)
    (hF : P.IsHorizontal L₀ L₁ H) (hneg : ¬P.LineStable) :
    ∃ (q₀ y₀ s₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ), q₀ ∈ Icc 0 H ∧ q₀ < s₀ ∧ s₀ < H ∧
      IsPlaneFamily false L₀ H Ψ J ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ u, s₀ < u.1 ∨ s₀ < (Ψ c u).1 → (Ψ c u).1 = u.1) ∧
      planeEnergy P false L₀ H y₀ Ψ J q₀ < 0 := by
  obtain ⟨y₀, z₀, m, M, C, K, ζ₁, g₁, j₁, hm, hz₀, hζ1, hζ2, hζ3, hg1, hg2, hg3, hg4, hj1, hj2, hj3, hE1⟩ :=
    exists_line_data hP hF h₀ hH hneg
  have hG := continuous_integrand (y₀ := y₀) hP hF hH hm
  obtain ⟨q₀, d, r, C', ζ₂, g₂, hd, hq₀, hζ4, hζ5, hζ6, hg5, hg6, hr, hg7, hg8, hE2⟩ :=
    exists_graph hG (integrand_mono hm) h₀ hH hz₀ hζ1 hζ2 hζ3 hg1 hg2 hg3 hg4 hj1 hj3 hE1
  obtain ⟨r', ζ, g, J, hr', hζ, hζp, hζm, hg, hgp, hgr, hgi, hJ, hJp, hJm, hE⟩ :=
    exists_smooth_graph hG h₀ hd hr hq₀ hζ4 hζ5 hζ6 hg5 hg6 hg7 hg8 hj1 hj2 hj3 hE2
  obtain ⟨X, hX, hXg, hXp⟩ := exists_primitive h₀ hg hgp hgi
  have hq1 := hq₀.1
  have hq2 := hq₀.2
  obtain ⟨β, hβ, hβq, hβ0, hβ1, hβd⟩ := exists_fixed_tent (a := 0) (a' := d / 2) (b' := H - d / 2) (b := H - d / 4)
    (q₀ := q₀) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
  have hq₀' : q₀ ∈ Icc 0 H := ⟨by linarith, by linarith⟩
  have hfam : ∀ b' ≥ H - d / 4, IsPlaneFamily false L₀ b' (planeMap q₀ β ζ X) J := fun b' hb' =>
    isPlaneFamily_planeMap h₀ le_rfl hb' hβ hβ0 hβ1 hβd (by linarith) hζ hζp hζm hX hXg hXp hr' hgr hJ hJp hm hJm
  refine ⟨q₀, y₀, H - d / 4, planeMap q₀ β ζ X, J, hq₀', by linarith, by linarith, hfam H (by linarith),
    fun c hc u hu => ?_, ?_⟩
  · exact height_eq_of_strip (by linarith) (fun b' hb' u => (hfam b' hb').strip c hc u) hu
  · refine lt_of_eq_of_lt ?_ hE
    refine setIntegral_congr_fun measurableSet_Icc fun l _ => ?_
    have h1 := hζm l
    refine planeW_eq hF hq₀' ⟨by linarith [h1.1], by linarith [h1.2]⟩ (hJm l).1 (planeMap_one hβq l) ?_
    rw [fderiv_planeMap_snd hβ hζ hX hXg]
    simp [hβq]

/-! ### Motions of the layer that are the identity near the upper plate -/

section space

variable {G : Region} {L₀ L₁ H : ℝ}

theorem smoothUpTo_slice {Y : ℝ → Space → Space} {D : Set Space}
    (hY : SmoothUpTo (Icc (0 : ℝ) 1 ×ˢ D) fun q : ℝ × Space => Y q.1 q.2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SmoothUpTo D (Y t) := by
  obtain ⟨U, hU, hDU, hf⟩ := hY
  refine ⟨(fun a : Space => (t, a)) ⁻¹' U, hU.preimage (by fun_prop), fun a ha => hDU ⟨ht, ha⟩, ?_⟩
  exact hf.comp (f := fun a : Space => (t, a)) (contDiff_const.prodMk contDiff_id).contDiffOn fun a ha => ha

theorem fderiv_eq_of_eqOn {D : Set Space} (hu : UniqueDiffOn ℝ D) {X X' : Space → Space} (hX : SmoothUpTo D X)
    (hX' : SmoothUpTo D X') (h : EqOn X' X D) {a : Space} (ha : a ∈ D) : fderiv ℝ X' a = fderiv ℝ X a := by
  have h1 := (hX'.differentiableAt ha).hasFDerivAt.hasFDerivWithinAt (s := D)
  have h2 := (hX.differentiableAt ha).hasFDerivAt.hasFDerivWithinAt (s := D)
  exact (hu a ha).eq h1 (h2.congr h (h ha))

/-- A smooth map that agrees with a map of the plasma on the closed region is a map of the plasma. -/
theorem isPlasmaMap_of_eqOn (hG : G.IsRegular) (hu : UniqueDiffOn ℝ G.carrier) {X X' : Space → Space}
    (hX : G.IsPlasmaMap X) (hX' : SmoothUpTo G.carrier X') (h : EqOn X' X G.carrier) : G.IsPlasmaMap X' where
  smooth := hX'
  bijOn := hX.bijOn.congr h.symm
  det_pos := fun a ha => by
    rw [fderiv_eq_of_eqOn hu hX.smooth hX' h ha]
    exact hX.det_pos a ha
  periodic := fun a ha p hp => by
    rw [h ha, h (hG.add_mem a ha p hp), hX.periodic a ha p hp]
  held := fun a ha => by
    rw [h (hG.isClosed.frontier_subset (hG.held_subset ha)), hX.held a ha]

theorem energy_eq_of_eqOn {P : Plasma} (hG : P.region.IsRegular) (hu : UniqueDiffOn ℝ P.region.carrier)
    {X X' : Space → Space} (hX : SmoothUpTo P.region.carrier X) (hX' : SmoothUpTo P.region.carrier X')
    (h : EqOn X' X P.region.carrier) : P.energy X' = P.energy X := by
  refine setIntegral_congr_fun hG.measurableSet_cell fun a ha => ?_
  have ha' := hG.cell_subset ha
  simp only [Plasma.energyDensity]
  rw [fderiv_eq_of_eqOn hu hX hX' h ha', h ha']

theorem uniqueDiffOn_layer (hG : (layer L₀ L₁ H ∅).IsRegular) (hH : 0 < H) :
    UniqueDiffOn ℝ (layer L₀ L₁ H ∅).carrier := by
  refine uniqueDiffOn_convex convex_layer ?_
  rw [nonempty_iff_ne_empty]
  intro h
  have h1 := hG.closure_interior
  rw [h, closure_empty] at h1
  have h2 : (0 : Space) ∈ (layer L₀ L₁ H ∅).carrier := by
    rw [mem_layer_carrier]
    simp [hH.le]
  rw [← h1] at h2
  exact h2

/-- If the maps are the identity in the upper part of one period, they are the identity in the upper part of the layer. -/
theorem eq_self_of_place {Y : ℝ → Space → Space} (hY : (layer L₀ L₁ H ∅).IsMotion Y) (h₁ : 0 < L₁) {y₀ s₂ : ℝ}
    (hs₂ : 0 ≤ s₂) (h : ∀ t p, |p.2| < L₁ / 2 → s₂ ≤ p.1.1 → Y t (place false y₀ p) = place false y₀ p) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Space, s₂ ≤ a 2 → a 2 ≤ H → Y t a = a := by
  intro t ht a ha haH
  set n : ℤ := round ((a 1 - y₀) / L₁) with hn
  set r : ℝ := a 1 - y₀ - n * L₁ with hr
  have hrb : |r| ≤ L₁ / 2 := by
    have h1 := abs_sub_round ((a 1 - y₀) / L₁)
    have h2 : r = ((a 1 - y₀) / L₁ - n) * L₁ := by rw [hr]; field_simp
    rw [h2, abs_mul, abs_of_pos h₁]
    nlinarith
  let b : ℝ → Space := fun e => place false y₀ ((a 2, a 0), (1 - e) * r)
  have hb : Continuous b := (continuous_place y₀).comp (by fun_prop)
  have hbD : ∀ e, b e ∈ (layer L₀ L₁ H ∅).carrier := fun e => ⟨hs₂.trans ha, haH⟩
  have hYc : Continuous fun e => Y t (b e) := (hY.isPlasmaMap t ht).smooth.continuousOn.comp_continuous hb hbD
  have h1 : Ioo (0 : ℝ) 1 ⊆ {e | Y t (b e) = b e} := by
    intro e he
    refine h t _ ?_ ha
    simp only [abs_mul]
    rw [abs_of_pos (by linarith [he.2] : 0 < 1 - e)]
    have h2 : (1 - e) * |r| ≤ (1 - e) * (L₁ / 2) := mul_le_mul_of_nonneg_left hrb (by linarith [he.2])
    nlinarith [mul_pos he.1 h₁]
  have h2 := closure_minimal h1 (isClosed_eq hYc hb)
  rw [closure_Ioo (by norm_num)] at h2
  have h3 : Y t (b 0) = b 0 := h2 ⟨le_rfl, zero_le_one⟩
  have h4 : a = b 0 + !₂[0, n * L₁, 0] := by
    ext i
    fin_cases i
    · simp [b, place, axes]
    · simp [b, place, axes, hr]
      ring
    · simp [b, place, axes]
  have h5 : (!₂[0, n * L₁, 0] : Space) ∈ (layer L₀ L₁ H ∅).periods := mem_layer_periods.2 ⟨0, n, by simp⟩
  have h6 := (hY.isPlasmaMap t ht).periodic _ (hbD 0) _ h5
  rw [h3, ← h4] at h6
  exact h6

/-- A motion that is the identity in the upper part of the layer agrees at its end with a motion that is the identity
at all points above some height. -/
theorem exists_cut {Y : ℝ → Space → Space} (hG : (layer L₀ L₁ H ∅).IsRegular)
    (hY : (layer L₀ L₁ H ∅).IsMotion Y) {s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hs : s₂ < H)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Space, s₂ ≤ a 2 → a 2 ≤ H → Y t a = a) :
    ∃ Y', (layer L₀ L₁ H ∅).IsMotion Y' ∧ (∃ H' < H, ∀ (t : ℝ) (a : Space), H' ≤ a 2 → Y' t a = a) ∧
      ∀ a ∈ (layer L₀ L₁ H ∅).carrier, Y' 1 a = Y 1 a := by
  classical
  have hu := uniqueDiffOn_layer hG (hs₂.trans_lt hs)
  set H' : ℝ := (s₂ + H) / 2 with hH'
  have h1 : s₂ < H' := by rw [hH']; linarith
  have h2 : H' < H := by rw [hH']; linarith
  have hτ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let Y' : ℝ → Space → Space := fun t a => if H' ≤ a 2 then a else Y (Real.smoothTransition t) a
  have htop : ∀ t, ∀ a : Space, H' ≤ a 2 → Y' t a = a := fun t a ha => ite_eq_left ha
  have hlow : ∀ t, ∀ a : Space, a 2 < H' → Y' t a = Y (Real.smoothTransition t) a := fun t a ha =>
    ite_eq_right (not_le.2 ha)
  have heq : ∀ t, EqOn (Y' t) (Y (Real.smoothTransition t)) (layer L₀ L₁ H ∅).carrier := by
    intro t a ha
    rcases le_or_gt H' (a 2) with h3 | h3
    · rw [htop t a h3, h _ (hτ t) a (h1.le.trans h3) ha.2]
    · exact hlow t a h3
  have hmid : ∀ t, ∀ a : Space, s₂ < a 2 → Y' t a = a := by
    intro t a ha
    rcases le_or_gt H' (a 2) with h3 | h3
    · exact htop t a h3
    · rw [hlow t a h3, h _ (hτ t) a ha.le (h3.trans h2).le]
  have hc2 : Continuous fun q : ℝ × Space => q.2 2 := by fun_prop
  have hsm : SmoothUpTo (Icc (0 : ℝ) 1 ×ˢ (layer L₀ L₁ H ∅).carrier) fun q : ℝ × Space => Y' q.1 q.2 := by
    obtain ⟨U, hU, hDU, hf⟩ := hY.smooth
    have hg : ContDiff ℝ ∞ fun q : ℝ × Space => (Real.smoothTransition q.1, q.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hV₁ : IsOpen ((fun q : ℝ × Space => (Real.smoothTransition q.1, q.2)) ⁻¹' U ∩ {q | q.2 2 < H'}) :=
      (hU.preimage hg.continuous).inter (isOpen_lt hc2 continuous_const)
    have hV₂ : IsOpen {q : ℝ × Space | s₂ < q.2 2} := isOpen_lt continuous_const hc2
    refine ⟨_, hV₁.union hV₂, fun q hq => ?_, ContDiffOn.union_of_isOpen ?_ ?_ hV₁ hV₂⟩
    · rcases lt_or_ge (q.2 2) H' with h3 | h3
      · exact Or.inl ⟨hDU ⟨hτ _, hq.2⟩, h3⟩
      · exact Or.inr (h1.trans_le h3)
    · exact (hf.comp hg.contDiffOn fun q hq => hq.1).congr fun q hq => hlow _ _ hq.2
    · exact contDiff_snd.contDiffOn.congr fun q hq => hmid _ _ hq
  refine ⟨Y', ⟨hsm, fun t ht => ?_, fun a ha => ?_⟩, ⟨H', h2, htop⟩, fun a ha => ?_⟩
  · exact isPlasmaMap_of_eqOn hG hu (hY.isPlasmaMap _ (hτ t)) (smoothUpTo_slice hsm ht) (heq t)
  · rw [heq 0 ha, Real.smoothTransition.zero, hY.start a ha]
  · rw [heq 1 ha, Real.smoothTransition.one]

end space

/-! ### The energy -/

section energy

theorem eventually_small (A : ℝ) {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), A * d ^ n < B := by
  have h : Tendsto (fun d : ℝ => A * d ^ n) (nhds 0) (nhds (A * 0 ^ n)) := by
    exact (continuous_const.mul (continuous_pow n)).tendsto 0
  rw [zero_pow hn, mul_zero] at h
  exact (h.eventually (gt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds

theorem mul_le_one_of_mem {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx hy).trans (by rwa [one_mul])

theorem integral_le_const {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ l ∈ Icc a b, f l ≤ c) : ∫ l in Icc a b, f l ≤ c * (b - a) := by
  have h1 := setIntegral_mono_on (hf.integrableOn_compact isCompact_Icc)
    (show IntegrableOn (fun _ : ℝ => c) (Icc a b) from continuous_const.integrableOn_Icc) measurableSet_Icc h
  refine h1.trans (le_of_eq ?_)
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]

theorem integral_le_shift {a b e : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : ∀ l ∈ Icc a b, f l ≤ g l + e) :
    ∫ l in Icc a b, f l ≤ (∫ l in Icc a b, g l) + e * (b - a) := by
  have hc : IntegrableOn (fun _ : ℝ => e) (Icc a b) := continuous_const.integrableOn_Icc
  have hg' := hg.integrableOn_compact (μ := volume) isCompact_Icc
  refine (setIntegral_mono_on (hf.integrableOn_compact isCompact_Icc) (hg'.add hc) measurableSet_Icc h).trans
    (le_of_eq ?_)
  have h1 := integral_add hg' hc
  simp only [Pi.add_apply] at h1 ⊢
  rw [h1, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    mul_comm e]

theorem continuousOn_planeW_line {P : Plasma} {vert : Bool} {L₀ H q₀ y₀ q Λ : ℝ} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J : ℝ → ℝ}
    (cW : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => planeW P vert y₀ Ψ J z.1 z.2) (Icc 0 1 ×ˢ planeBox vert L₀ H q₀))
    (hq : ∀ l ∈ Icc 0 Λ, (q, l) ∈ planeBox vert L₀ H q₀) :
    ContinuousOn (fun l => planeW P vert y₀ Ψ J 1 (q, l)) (Icc 0 Λ) :=
  ContinuousOn.comp (g := fun z : ℝ × (ℝ × ℝ) => planeW P vert y₀ Ψ J z.1 z.2) (f := fun l : ℝ => ((1 : ℝ), (q, l)))
    cW (Continuous.continuousOn (by fun_prop)) fun l hl => ⟨⟨zero_le_one, le_rfl⟩, hq l hl⟩

/-- The motion that belongs to a local family, together with its relation to the family. -/
theorem exists_motion_energy {P : Plasma} {L₀ L₁ H y₁ : ℝ} {F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hP : P.IsEquilibrium)
    (hS : P.IsStraight false L₀ L₁ H) (hF : IsLocalMotion false L₀ H y₁ F) (h₀ : 0 < L₀) (hy₁ : 0 < y₁)
    (hy : 2 * y₁ < L₁) (hH : 0 < H) (q₀ y₀ : ℝ) :
    ∃ Y, P.region.IsMotion Y ∧ (∀ t p, |p.2| < L₁ / 2 → Y t (place false y₀ p) = place false y₀ (F t p)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, P.energy (Y t) - P.energy id =
        ∫ q in crossRange false L₀ H q₀, ∫ y in Icc (-(L₁ / 2)) (L₁ / 2), ∫ l in alongRange false L₀ H,
          localW P false y₀ (F t) ((q, l), y) := by
  have h₁ : 0 < L₁ := by linarith
  obtain ⟨Y, hY, hYF⟩ := hF.exists_motion h₀ hy₁ hy hH y₀
  have hR := hS.region_eq
  rw [← hR] at hY
  refine ⟨Y, hY, fun t p hp => (hYF t p hp).1, fun t ht => ?_⟩
  have hm := hY.isPlasmaMap t ht
  have hb : Bornology.IsBounded P.region.cell := by
    rw [hR]
    exact isBounded_layer_cell
  have hper := hP.w_map_periodic hm
  have hc := hP.continuousOn_w hm
  rw [hP.energy_sub_energy_id hb hm]
  have h1 := integral_cell_eq false h₀ h₁ hH q₀ y₀ (f := fun a => P.w a (Y t a) (fderiv ℝ (Y t) a (P.field a))
    (fderiv ℝ (Y t) a).det) (by rw [← hR]; exact hc) (by rw [← hR]; exact hper)
  rw [hR, h1]
  refine setIntegral_congr_fun measurableSet_Icc fun q hq => ?_
  have h2 : (Ioo (-(L₁ / 2)) (L₁ / 2) : Set ℝ) =ᵐ[volume] Icc (-(L₁ / 2)) (L₁ / 2) := Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set h2, ← setIntegral_congr_set h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy' => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun l hl => ?_
  obtain ⟨h3, h4⟩ := hYF t ((q, l), y) (abs_lt.2 hy')
  have hmem : place false y₀ ((q, l), y) ∈ P.region.carrier := by
    rw [hR, place_mem_iff]
    exact hq
  simp only [localW, h3, h4, det_axes_comp]
  congr 1
  rw [(hS.field_eq hmem).1]
  simp only [ContinuousLinearMap.comp_apply, map_smul, coords_axes]

set_option maxHeartbeats 4000000 in
-- the proof chooses about ten constants, one after another
/-- If a family of plane maps moves the line `q = q₀` to a curve of negative energy and keeps the heights above `s₀ > q₀`,
there is a motion to a state of lower energy that is the identity near the upper plate, in one period. -/
theorem exists_motion {P : Plasma} {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (hP : P.IsEquilibrium)
    (hS : P.IsStraight false L₀ L₁ H) {q₀ y₀ s₀ s₁ s₂ : ℝ} (hq₀ : q₀ ∈ Icc 0 H) (hqs : q₀ < s₀) (hs : s₀ < s₁)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ q ≤ s₁, θ q = 1) (hθ0 : ∀ q, s₂ ≤ q → θ q = 0)
    {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J : ℝ → ℝ} (hΨ : IsPlaneFamily false L₀ H Ψ J)
    (hkeep : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, s₀ < u.1 ∨ s₀ < (Ψ c u).1 → (Ψ c u).1 = u.1)
    (hneg : planeEnergy P false L₀ H y₀ Ψ J q₀ < 0) :
    ∃ Y, P.region.IsMotion Y ∧
      (∀ t p, |p.2| < L₁ / 2 → s₂ ≤ p.1.1 → Y t (place false y₀ p) = place false y₀ p) ∧
      P.energy (Y 1) < P.energy id := by
  have hΨ' := hΨ.toIsSheetFamily
  have hR := hS.region_eq
  -- the ranges of the coordinates
  obtain ⟨α, β, hαβ, hcross, hqαβ⟩ : ∃ α β : ℝ, α < β ∧ crossRange false L₀ H q₀ = Icc α β ∧ q₀ ∈ Icc α β :=
    ⟨0, H, hH, rfl, hq₀⟩
  obtain ⟨Λ, hΛ, halong⟩ : ∃ Λ : ℝ, 0 < Λ ∧ alongRange false L₀ H = Icc 0 Λ := ⟨L₀, h₀, rfl⟩
  set B := planeBox false L₀ H q₀ with hB
  have hBeq : B = Icc α β ×ˢ Icc 0 Λ := by rw [hB, planeBox, hcross, halong]
  have hBc : IsCompact B := isCompact_planeBox q₀
  -- bounds for the plane maps
  have cW := continuousOn_planeW hP hS hΨ q₀ y₀
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod hBc).exists_bound_of_continuousOn cW
  have cD := continuous_planeDeriv hΨ'
  obtain ⟨Ce, hCe⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hBc).exists_bound_of_continuousOn cD.continuousOn
  have hQ : Bornology.IsBounded ((fun z : ℝ × (ℝ × ℝ) => Ψ z.1 z.2) '' (Icc (0 : ℝ) 1 ×ˢ B)) :=
    ((isCompact_Icc.prod hBc).image hΨ.contDiff.continuous).isBounded
  obtain ⟨Cs, hCs0, hCs⟩ := exists_bound_sheetShift hΨ' hQ
  obtain ⟨Cf', hCf'⟩ := hΨ.factor_le
  obtain ⟨Ch, hCh1, hCh⟩ := exists_thickness h₀ q₀
  obtain ⟨χ, ⟨Cχ', hCχ'⟩, hχ⟩ := exists_cutoff (y₀ := L₁ / 8) (y₁ := L₁ / 4) (by linarith) (by linarith)
  set Cf := max Cf' 0 with hCf
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  have hCfac : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, 1 + c * (J u.2 - 1) ≤ Cf * (fderiv ℝ (Ψ c) u).det := fun c hc u =>
    (hCf' c hc u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΨ.det_pos c hc u).le)
  set Cχ := max Cχ' 0 with hCχdef
  have hCχ0 : 0 ≤ Cχ := le_max_right _ _
  have hCχ : ∀ y, |deriv χ y| ≤ Cχ := fun y => (hCχ' y).trans (le_max_left _ _)
  set Ce₁ := max Ce 0 with hCe₁
  have hCe0 : 0 ≤ Ce₁ := le_max_right _ _
  -- the compact set of places
  have hK : IsCompact (place false y₀ '' (B ×ˢ Icc (-(L₁ / 2)) (L₁ / 2))) :=
    (hBc.prod isCompact_Icc).image (continuous_place y₀)
  have hKD : place false y₀ '' (B ×ˢ Icc (-(L₁ / 2)) (L₁ / 2)) ⊆ P.region.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hR, place_mem_iff]
    exact planeBox_height hp.1
  obtain ⟨Co, hCo0, hCo⟩ := hP.exists_outer_bound hK hKD
  -- the choice of the constants
  set F₀ := planeEnergy P false L₀ H y₀ Ψ J q₀ with hF₀
  set e₀ := -F₀ / (4 * Λ) with he₀
  have he₀0 : 0 < e₀ := by rw [he₀]; exact div_pos (by linarith) (by linarith)
  set m₀ := -F₀ / 2 with hm₀
  have hm₀0 : 0 < m₀ := by rw [hm₀]; linarith
  obtain ⟨r₁, hr₁, hin⟩ := exists_innerW_close hP hS hΨ q₀ y₀ he₀0
  obtain ⟨r₂, hr₂, hline⟩ : ∃ r₂ > 0, ∀ q ∈ Icc α β, |q - q₀| < r₂ → ∀ l ∈ Icc 0 Λ,
      planeW P false y₀ Ψ J 1 (q, l) ≤ planeW P false y₀ Ψ J 1 (q₀, l) + e₀ := by
    have h2 := (isCompact_Icc.prod hBc).uniformContinuousOn_of_continuous cW
    obtain ⟨r, hr, h3⟩ := Metric.uniformContinuousOn_iff.1 h2 e₀ he₀0
    refine ⟨r, hr, fun q hq hqr l hl => ?_⟩
    have h4 := h3 (1, (q, l)) ⟨by simp, by show ((q, l) : ℝ × ℝ) ∈ B; rw [hBeq]; exact ⟨hq, hl⟩⟩ (1, (q₀, l))
      ⟨by simp, by show ((q₀, l) : ℝ × ℝ) ∈ B; rw [hBeq]; exact ⟨hqαβ, hl⟩⟩ (by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
        simpa using hqr)
    rw [Real.dist_eq] at h4
    linarith [(abs_lt.1 h4).2]
  set M := max 2 Ch with hM
  have hM2 : 2 ≤ M := le_max_left _ _
  set C₀ := (|C₁| + e₀) * Λ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set Cm := (Cχ + Ce₁ + 1) * Cs * M with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  set C₂ := Co * (2 * Cm ^ 2) * Λ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set η := min (1 / 2) (m₀ / (2 * (C₀ + m₀))) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηm : η * (C₀ + m₀) ≤ m₀ / 2 := by
    calc η * (C₀ + m₀) ≤ m₀ / (2 * (C₀ + m₀)) * (C₀ + m₀) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = m₀ / 2 := by field_simp
  obtain ⟨κ, hκ, hκ1⟩ := hχ η hη0 hη1
  obtain ⟨d₁, hd₁, hneg₁⟩ := integral_neg_of_ribbon_bounds (Y := L₁ / 2) hαβ hqαβ hC₀0 hC₂0 hm₀0 hη0 hη1 hηm
  -- a small thickness
  obtain ⟨d, hd0, hd1, hdL, hdd₁, hdr₂, s1, s2, s3, s4, s5, hds⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 4 * d ≤ L₀ ∧ d < d₁ ∧
      d < r₂ ∧ M * d ^ 3 < L₁ / 8 ∧ M * d ^ 3 < r₁ ∧ Cm * d ^ 3 < r₁ ∧ Cm * d ^ 3 < 1 / 2 ∧
      (Cχ * ((Cf + 1) * M)) * d ^ 3 < 1 ∧ d < s₀ - q₀ := by
    have e0 : ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), 0 < d := self_mem_nhdsWithin
    have e1 := eventually_small 1 (B := 1) one_pos one_ne_zero
    have e2 := eventually_small 4 h₀ one_ne_zero
    have e3 := eventually_small 1 hd₁ one_ne_zero
    have e4 := eventually_small 1 hr₂ one_ne_zero
    have e5 := eventually_small M (B := L₁ / 8) (by linarith) three_ne_zero
    have e6 := eventually_small M hr₁ three_ne_zero
    have e7 := eventually_small Cm hr₁ three_ne_zero
    have e8 := eventually_small Cm (B := 1 / 2) (by norm_num) three_ne_zero
    have e9 := eventually_small (Cχ * ((Cf + 1) * M)) one_pos three_ne_zero
    have e10 := eventually_small 1 (sub_pos.2 hqs) one_ne_zero
    obtain ⟨d, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := (e0.and (e1.and (e2.and (e3.and (e4.and (e5.and
      (e6.and (e7.and (e8.and (e9.and e10)))))))))).exists
    simp only [pow_one, one_mul] at x1 x2 x3 x4 x10
    exact ⟨d, x0, x1.le, x2.le, x3, x4, x5, x6, x7, x8, x9, x10⟩
  obtain ⟨h, hh, hh1, hh', hper, hnear, hfarh⟩ := hCh d hd0 hd1 hdL false
  have hh0 : ∀ q, 0 < h q := fun q => (pow_pos hd0 6).trans_le (hh1 q).1
  set mh := M * d ^ 3 with hmh
  have hmh0 : 0 < mh := by positivity
  have hhm : ∀ q, h q ≤ mh := fun q => by
    have x1 : d ^ 4 ≤ d ^ 3 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
    have x2 : d ^ 6 ≤ d ^ 3 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
    have x3 : 2 * d ^ 3 ≤ M * d ^ 3 := mul_le_mul_of_nonneg_right hM2 (by positivity)
    linarith [(hh1 q).2]
  have hhm' : ∀ q, |deriv h q| ≤ mh := fun q =>
    (hh' q).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hhy : ∀ q, h q < L₁ / 8 := fun q => (hhm q).trans_lt s1
  have hsmall : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u y, |deriv χ y| * |outerShift Ψ J h κ τ u| < 1 := by
    intro τ hτ u y
    have x1 := abs_outerShift_le hΨ' hκ hCf0 hCfac hh0 hhm hτ u
    calc |deriv χ y| * |outerShift Ψ J h κ τ u| ≤ Cχ * ((Cf + 1) * mh) :=
          mul_le_mul (hCχ y) x1 (abs_nonneg _) hCχ0
      _ = (Cχ * ((Cf + 1) * M)) * d ^ 3 := by rw [hmh]; ring
      _ < 1 := s5
  have hloc := hΨ.isLocalMotion hκ hh hh0 hhy (fun hv => hper hv) hsmall
  -- the energy of the lines
  let F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun t => ribbon Ψ J h κ χ (Real.smoothTransition t)
  let G : ℝ → ℝ → ℝ → ℝ := fun t q y => ∫ l in Icc 0 Λ, localW P false y₀ (F t) ((q, l), y)
  have hz : ∀ t p, s₀ < p.1.1 ∨ s₀ < (F t p).1.1 → (F t p).1.1 = p.1.1 := fun t p hp =>
    hkeep _ ⟨mul_nonneg (Real.smoothTransition.nonneg t) (hκ.core_mem _).1,
      mul_le_one_of_mem (Real.smoothTransition.le_one t) (hκ.core_mem _).1 (hκ.core_mem _).2⟩ p.1 hp
  have hloc' : IsLocalMotion false L₀ H (L₁ / 4) (cutTime θ F) := isLocalMotion_cutTime hloc hθ hz hs hθ1
  obtain ⟨Y, hY, hYF, hE⟩ := exists_motion_energy hP hS hloc' h₀ (by linarith : (0 : ℝ) < L₁ / 4) (by linarith) hH q₀ y₀
  have hτmem : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hcontW : ∀ t, ContinuousOn (localW P false y₀ (F t)) {p | height false p.1 ∈ Icc 0 H} :=
    fun t => continuousOn_localW hP hS hloc t
  have hboxmem : ∀ q ∈ Icc α β, ∀ l ∈ Icc 0 Λ, (q, l) ∈ B := fun q hq l hl => by rw [hBeq]; exact ⟨hq, hl⟩
  have hlcont : ∀ t, ∀ q ∈ Icc α β, ∀ y, ContinuousOn (fun l => localW P false y₀ (F t) ((q, l), y)) (Icc 0 Λ) := by
    intro t q hq y
    exact (hcontW t).comp (by fun_prop : ContinuousOn (fun l : ℝ => ((q, l), y)) _)
      fun l hl => planeBox_height (hboxmem _ hq _ hl)
  -- in the ribbon the energy density is close to that of the plane map
  have hribbon : ∀ t, ∀ q ∈ Icc α β, ∀ l ∈ Icc 0 Λ, ∀ y, |y| ≤ h q →
      localW P false y₀ (F t) ((q, l), y) ≤
        planeW P false y₀ Ψ J (Real.smoothTransition t * κ (y / h q)) (q, l) + e₀ := by
    intro t q hq l hl y hy
    have hu := hboxmem q hq l hl
    have hs : y / h q ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos (hh0 q)]
      exact div_le_one_of_le₀ hy (hh0 q).le
    have hc : Real.smoothTransition t * κ (y / h q) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hτmem t).1 (hκ.core_mem _).1, mul_le_one_of_mem (hτmem t).2 (hκ.core_mem _).1 (hκ.core_mem _).2⟩
    have hv : Ψ (Real.smoothTransition t * κ (y / h q)) (q, l) ∈
        (fun z : ℝ × (ℝ × ℝ) => Ψ z.1 z.2) '' (Icc (0 : ℝ) 1 ×ˢ B) := ⟨(_, (q, l)), ⟨hc, hu⟩, rfl⟩
    obtain ⟨b1, -, b3, -⟩ := hCs h κ χ _ _ hκ hh hh0 mh hmh0 hhm hhm' _ (hτmem t) _ hv _ hs
    have hCsm : Cs * mh ≤ Cm * d ^ 3 := by
      have : Cs * mh = 1 * Cs * M * d ^ 3 := by rw [hmh]; ring
      rw [this, hCm]
      gcongr
      linarith
    rw [show F t = ribbon Ψ J h κ χ (Real.smoothTransition t) from rfl,
      localW_ribbon_core hΨ' hκ hh hh0 hhy (hτmem t) (u := (q, l)) hy]
    refine hin _ hc _ hu _ _ _ ((hy.trans (hhm q)).trans s2.le) ?_ ?_
    · have x1 : (ribbon Ψ J h κ χ (Real.smoothTransition t) ((q, l), y)).2 =
          y / h q * h (Ψ (Real.smoothTransition t * κ (y / h q)) (q, l)).1 +
            sheetShift Ψ J h κ (Real.smoothTransition t) (Ψ (Real.smoothTransition t * κ (y / h q)) (q, l))
              (y / h q) := by
        simp only [ribbon]
        rw [hκ.outer_one, one_mul]
        rw [abs_mul, abs_of_pos (hh0 _)]
        calc |y / h q| * h (Ψ (Real.smoothTransition t * κ (y / h q)) (q, l)).1
            ≤ 1 * h (Ψ (Real.smoothTransition t * κ (y / h q)) (q, l)).1 :=
              mul_le_mul_of_nonneg_right (abs_le.2 hs) (hh0 _).le
          _ ≤ L₁ / 8 := by rw [one_mul]; exact (hhy _).le
      rw [x1]
      exact (b1.trans hCsm).trans s3.le
    · rw [← Real.norm_eq_abs]
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      have x2 : ‖fderiv ℝ (Ψ (Real.smoothTransition t * κ (y / h q))) (q, l) (0, 1)‖ ≤ Ce₁ :=
        (hCe (_, (q, l)) ⟨hc, hu⟩).trans (le_max_left _ _)
      calc _ ≤ (Cs * mh) * Ce₁ := mul_le_mul b3 x2 (norm_nonneg _) (by positivity)
        _ = Ce₁ * Cs * M * d ^ 3 := by rw [hmh]; ring
        _ ≤ Cm * d ^ 3 := by rw [hCm]; gcongr; linarith
        _ ≤ r₁ := s3.le
  have hbound₁ : ∀ t, ∀ q ∈ Icc α β, ∀ y ∈ Icc (-(L₁ / 2)) (L₁ / 2), |y| ≤ h q → G t q y ≤ C₀ := by
    intro t q hq y _ hy
    have x1 := integral_le_const hΛ.le (hlcont t q hq y) (c := |C₁| + e₀) fun l hl => by
      have hc : Real.smoothTransition t * κ (y / h q) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hτmem t).1 (hκ.core_mem _).1, mul_le_one_of_mem (hτmem t).2 (hκ.core_mem _).1 (hκ.core_mem _).2⟩
      have x2 := hC₁ (_, (q, l)) ⟨hc, hboxmem q hq l hl⟩
      rw [Real.norm_eq_abs] at x2
      linarith [hribbon t q hq l hl y hy, le_abs_self (planeW P false y₀ Ψ J
        (Real.smoothTransition t * κ (y / h q)) (q, l)), le_abs_self C₁]
    simpa [G, hC₀] using x1
  have hbound₂ : ∀ t, ∀ q ∈ Icc α β, ∀ y ∈ Icc (-(L₁ / 2)) (L₁ / 2), h q < |y| → G t q y ≤ C₂ * d ^ 6 := by
    intro t q hq y hyY hy
    have x1 := integral_le_const hΛ.le (hlcont t q hq y) (c := Co * (2 * (Cm * d ^ 3) ^ 2)) fun l hl => by
      have hu := hboxmem q hq l hl
      have hv : ((q, l) : ℝ × ℝ) ∈ (fun z : ℝ × (ℝ × ℝ) => Ψ z.1 z.2) '' (Icc (0 : ℝ) 1 ×ˢ B) :=
        ⟨(0, (q, l)), ⟨by simp, hu⟩, hΨ.zero _⟩
      obtain ⟨-, b2, -, b4⟩ := hCs h κ χ _ _ hκ hh hh0 mh hmh0 hhm hhm' _ (hτmem t) _ hv 1 (by simp)
      refine localW_ribbon_outer_le hS hΨ' hκ hh hh0 hCo hCo0 (hτmem t) (planeBox_height hu) hy
        ⟨((q, l), y), ⟨hu, hyY⟩, rfl⟩ ?_ s4.le ?_
      · calc _ ≤ Cχ * (Cs * mh) := mul_le_mul (hCχ y) b2 (abs_nonneg _) hCχ0
          _ = Cχ * Cs * M * d ^ 3 := by rw [hmh]; ring
          _ ≤ Cm * d ^ 3 := by rw [hCm]; gcongr; linarith
      · have x3 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
        have x4 := ContinuousLinearMap.le_opNorm (fderiv ℝ (outerShift Ψ J h κ (Real.smoothTransition t)) (q, l)) (0, 1)
        rw [x3, mul_one, Real.norm_eq_abs] at x4
        refine x4.trans ((show _ ≤ Cs * mh from b4).trans ?_)
        calc Cs * mh = 1 * Cs * M * d ^ 3 := by rw [hmh]; ring
          _ ≤ Cm * d ^ 3 := by rw [hCm]; gcongr; linarith
    refine (show G t q y ≤ _ from x1).trans (le_of_eq ?_)
    rw [hC₂]; ring
  have hbound₃ : ∀ q ∈ Icc α β, ∀ y ∈ Icc (-(L₁ / 2)) (L₁ / 2), |q - q₀| < d → |y| ≤ (1 - η) * h q →
      G 1 q y ≤ -m₀ := by
    intro q hq y _ hqd hy
    have hy' : |y| ≤ h q := hy.trans (by nlinarith [hh0 q])
    have hk : κ (y / h q) = 1 := hκ1 (y / h q) (by
      rw [abs_div, abs_of_pos (hh0 q), div_le_iff₀ (hh0 q)]; exact hy)
    have hlc := continuousOn_planeW_line cW (hboxmem q₀ hqαβ)
    have x1 := integral_le_shift hΛ.le (hlcont 1 q hq y) hlc (e := 2 * e₀) fun l hl => by
      have x2 := hribbon 1 q hq l hl y hy'
      rw [Real.smoothTransition.one, hk, one_mul] at x2
      have x3 := hline q hq (hqd.trans hdr₂) l hl
      linarith
    have x4 : ∫ l in Icc 0 Λ, planeW P false y₀ Ψ J 1 (q₀, l) = F₀ := by rw [hF₀, planeEnergy, halong]
    have x5 : 2 * e₀ * (Λ - 0) = -F₀ / 2 := by rw [he₀]; field_simp; ring
    rw [x4, x5] at x1
    have x6 : F₀ + -F₀ / 2 = -m₀ := by rw [hm₀]; ring
    rw [x6] at x1
    exact x1
  have hhY : ∀ q, h q ≤ L₁ / 2 := fun q => by linarith [hhy q]
  -- the energy of the lines under the new family
  let G' : ℝ → ℝ → ℝ := fun q y => ∫ l in Icc 0 Λ, localW P false y₀ (cutTime θ F 1) ((q, l), y)
  have hGG : ∀ q y, G' q y = G (θ q) q y := by
    intro q y
    refine setIntegral_congr_fun measurableSet_Icc fun l _ => ?_
    have x1 := localW_cutTime P y₀ hloc.contDiff hθ (fun t p h => hz t p (Or.inl h)) hs hθ1 1 ((q, l), y)
    rw [one_mul] at x1
    exact x1
  have hGcont' : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (Icc α β ×ˢ Icc (-(L₁ / 2)) (L₁ / 2)) := by
    refine continuousOn_integral (isCompact_Icc.prod isCompact_Icc)
      (f := fun (p : ℝ × ℝ) l => localW P false y₀ (cutTime θ F 1) ((p.1, l), p.2)) ?_
    exact (continuousOn_localW hP hS hloc' 1).comp
      (by fun_prop : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.2), p.1.2)) _)
      fun p hp => planeBox_height (hboxmem _ hp.1.1 _ hp.2)
  refine ⟨Y, hY, fun t p hp hps => ?_, ?_⟩
  · rw [hYF t p hp, cutTime, hθ0 _ hps, mul_zero]
    exact congrArg (place false y₀) (hloc.start p)
  · have x1 := hE 1 (by simp)
    rw [hcross, halong] at x1
    have x2 := hneg₁ d hd0 hdd₁ h hh.continuous hh1 hhY hnear
      (fun q _ hqd => hfarh q hqd fun hv => absurd hv (by simp)) G' hGcont'
      (fun q hq y hy hyh => by rw [hGG]; exact hbound₁ _ q hq y hy hyh)
      (fun q hq y hy hyh => by rw [hGG]; exact hbound₂ _ q hq y hy hyh)
      (fun q hq y hy hqd hyh => by
        rw [hGG, hθ1 q (by linarith [(abs_lt.1 hqd).2])]
        exact hbound₃ q hq y hy hqd hyh)
    have x3 : P.energy (Y 1) - P.energy id < 0 := by rw [x1]; exact x2
    linarith

end energy

/-- If an admitted curve lowers the energy of a line of a horizontal field, a state of lower energy can be reached by a
motion that does not move the points near the upper plate, at any value of the parameter `t`, also outside of `[0, 1]`. -/
theorem exists_lower_motion {P : Plasma} {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hneg : ¬P.LineStable) :
    ∃ Y, P.region.IsMotion Y ∧ (∃ H' < H, ∀ (t : ℝ) (a : Space), H' ≤ a 2 → Y t a = a) ∧
      P.energy (Y 1) < P.energy id := by
  obtain ⟨q₀, y₀, s₀, Ψ, J, hq₀, hqs, hsH, hΨ, hkeep, hE⟩ := exists_plane_family h₀ hH hP hF hneg
  obtain ⟨s₁, h01, h1H⟩ := exists_between hsH
  obtain ⟨s₂, h12, h2H⟩ := exists_between h1H
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := exists_step h12
  obtain ⟨Y, hY, hYs, hYE⟩ := exists_motion h₀ h₁ hH hP hF hq₀ hqs h01 hθ hθ1 hθ0 hΨ hkeep hE
  have hG := hP.region_regular
  have hR := hF.region_eq
  have hs₂ : 0 ≤ s₂ := by linarith [hq₀.1]
  rw [hR] at hY
  have hG' := hG
  rw [hR] at hG'
  obtain ⟨Y', hY', hid, heq⟩ :=
    exists_cut hG' hY hs₂ h2H (eq_self_of_place hY h₁ hs₂ hYs)
  have hu := uniqueDiffOn_layer hG' hH
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : P.energy (Y' 1) = P.energy (Y 1) := by
    refine energy_eq_of_eqOn hG ?_ ?_ ?_ ?_ <;> rw [hR]
    · exact hu
    · exact (hY.isPlasmaMap 1 h1).smooth
    · exact (hY'.isPlasmaMap 1 h1).smooth
    · exact heq
  refine ⟨Y', ?_, hid, h2 ▸ hYE⟩
  rw [hR]
  exact hY'

end CutMotion

/-- If an admitted curve lowers the energy of a line of a horizontal field, a state of lower energy can be reached by a
motion that does not move the points near the upper plate. -/
theorem exists_lower_motion_top {P : Plasma} {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hneg : ¬P.LineStable) :
    ∃ Y, P.region.IsMotion Y ∧ (∃ H' < H, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Space, H' ≤ a 2 → Y t a = a) ∧
      P.energy (Y 1) < P.energy id := by
  obtain ⟨Y, hY, ⟨H', hH', hid⟩, hE⟩ := CutMotion.exists_lower_motion h₀ h₁ hH hP hF hneg
  exact ⟨Y, hY, ⟨H', hH', fun t _ => hid t⟩, hE⟩

end PlasmaEnergy
