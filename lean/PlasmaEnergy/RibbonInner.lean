-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.PlaneEnergy
public import PlasmaEnergy.RibbonBounds
public import PlasmaEnergy.RibbonDerivative

public section

/-!
# The energy density in the ribbon

In the ribbon the function `w` differs little from its value for the plane map `Ψ c`, because the ribbon is thin and
its sheets are only slightly bent.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {vert : Bool} {L₀ L₁ H : ℝ}

/-- The function `w` is continuous in all variables for places in the region and `J > 0`. -/
theorem Plasma.IsEquilibrium.continuousOn_w_args (hP : P.IsEquilibrium) :
    ContinuousOn (fun z : Space × Space × Space × ℝ => P.w z.1 z.2.1 z.2.2.1 z.2.2.2)
      (P.region.carrier ×ˢ P.region.carrier ×ˢ univ ×ˢ Ioi 0) := by
  have h1 : MapsTo (fun z : Space × Space × Space × ℝ => z.1)
      (P.region.carrier ×ˢ P.region.carrier ×ˢ univ ×ˢ Ioi 0) P.region.carrier := fun z hz => hz.1
  have h2 : MapsTo (fun z : Space × Space × Space × ℝ => z.2.1)
      (P.region.carrier ×ˢ P.region.carrier ×ˢ univ ×ˢ Ioi 0) P.region.carrier := fun z hz => hz.2.1
  have c1 : Continuous fun z : Space × Space × Space × ℝ => z.1 := by fun_prop
  have c2 : Continuous fun z : Space × Space × Space × ℝ => z.2.1 := by fun_prop
  have c3 : Continuous fun z : Space × Space × Space × ℝ => z.2.2.1 := by fun_prop
  have c4 : Continuous fun z : Space × Space × Space × ℝ => z.2.2.2 := by fun_prop
  have cρ := hP.smooth_density.continuousOn.comp c1.continuousOn h1
  have cs := hP.smooth_entropy.continuousOn.comp c1.continuousOn h1
  have cB := hP.smooth_field.continuousOn.comp c1.continuousOn h1
  have cΦ1 := hP.smooth_potential.continuousOn.comp c1.continuousOn h1
  have cΦ2 := hP.smooth_potential.continuousOn.comp c2.continuousOn h2
  have cP1 := hP.continuousOn_totalPressure.comp c1.continuousOn h1
  have cP2 := hP.continuousOn_totalPressure.comp c2.continuousOn h2
  have hρ : ∀ z ∈ P.region.carrier ×ˢ P.region.carrier ×ˢ (univ : Set Space) ×ˢ Ioi (0 : ℝ),
      0 < P.density z.1 := fun z hz => hP.density_pos _ hz.1
  have hJ : ∀ z ∈ P.region.carrier ×ˢ P.region.carrier ×ˢ (univ : Set Space) ×ˢ Ioi (0 : ℝ),
      0 < z.2.2.2 := fun z hz => hz.2.2.2
  have e1 : ContinuousOn (fun z : Space × Space × Space × ℝ =>
      P.gas.energy (z.2.2.2 / P.density z.1) (P.entropy z.1))
      (P.region.carrier ×ˢ P.region.carrier ×ˢ univ ×ˢ Ioi 0) :=
    hP.gas_regular.contDiffOn.continuousOn.comp ((c4.continuousOn.div cρ fun z hz => (hρ z hz).ne').prodMk cs)
      fun z hz => ⟨div_pos (hJ z hz) (hρ z hz), mem_univ _⟩
  have e2 : ContinuousOn (fun z : Space × Space × Space × ℝ => P.gas.energy (1 / P.density z.1) (P.entropy z.1))
      (P.region.carrier ×ˢ P.region.carrier ×ˢ univ ×ˢ Ioi 0) :=
    hP.gas_regular.contDiffOn.continuousOn.comp ((continuousOn_const.div cρ fun z hz => (hρ z hz).ne').prodMk cs)
      fun z hz => ⟨div_pos one_pos (hρ z hz), mem_univ _⟩
  unfold Plasma.w
  exact ((((cρ.mul (e1.sub e2)).add (cρ.mul (cΦ2.sub cΦ1))).add
    ((((c3.norm.pow 2).continuousOn.div c4.continuousOn fun z hz => (hJ z hz).ne').sub
      (cB.norm.pow 2)).div_const 2)).add (cP2.mul c4.continuousOn)).sub cP1

theorem Plasma.IsEquilibrium.continuousOn_w_comp (hP : P.IsEquilibrium) {E : Type} [TopologicalSpace E] {S : Set E}
    {a x v : E → Space} {j : E → ℝ} (ha : ContinuousOn a S) (hx : ContinuousOn x S) (hv : ContinuousOn v S)
    (hj : ContinuousOn j S) (ma : MapsTo a S P.region.carrier) (mx : MapsTo x S P.region.carrier)
    (mj : ∀ z ∈ S, 0 < j z) : ContinuousOn (fun z => P.w (a z) (x z) (v z) (j z)) S :=
  hP.continuousOn_w_args.comp (f := fun z => (a z, x z, v z, j z)) (ha.prodMk (hx.prodMk (hv.prodMk hj)))
    fun z hz => ⟨ma hz, mx hz, mem_univ _, mj z hz⟩

/-- The function `w` for the ribbon map, as a function of the parameter `c` of the sheet, the point `u` of the plane, and
three small numbers: the coordinate `y`, the new coordinate `y`, and the bending of the sheet. -/
@[expose] noncomputable def innerW (P : Plasma) (vert : Bool) (y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ)
    (z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ)) : ℝ :=
  P.w (place vert y₀ (z.1.2, z.2.1)) (place vert y₀ (Ψ z.1.1 z.1.2, z.2.2.1))
    (axes vert (P.strength vert (place vert y₀ (z.1.2, z.2.1)) •
      (fderiv ℝ (Ψ z.1.1) z.1.2 (0, 1), z.2.2.2))) (1 + z.1.1 * (J z.1.2.2 - 1))

theorem innerW_zero (y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ) (c : ℝ) (u : ℝ × ℝ) :
    innerW P vert y₀ Ψ J ((c, u), (0, 0, 0)) = planeW P vert y₀ Ψ J c u := rfl

theorem continuous_place (y₀ : ℝ) : Continuous (place vert y₀) := by
  unfold place; fun_prop

theorem factor_pos {j c : ℝ} (hj : 0 < j) (hc : c ∈ Icc (0 : ℝ) 1) : 0 < 1 + c * (j - 1) := by
  rcases hc.1.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_pos h hj, hc.2]

/-- The derivative of the plane maps along the field is continuous in the parameter and the point. -/
theorem continuous_planeDeriv {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J : ℝ → ℝ} (hΨ : IsSheetFamily Ψ J) :
    Continuous fun z : ℝ × (ℝ × ℝ) => fderiv ℝ (Ψ z.1) z.2 (0, 1) := by
  have h2 : ContDiff ℝ 0 fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (Ψ q.1) q.2 :=
    ContDiff.fderiv (f := fun (q : ℝ × (ℝ × ℝ)) u => Ψ q.1 u) (m := ∞) (n := 0)
      (hΨ.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  exact h2.continuous.clm_apply continuous_const

theorem continuousOn_strength (hP : P.IsEquilibrium) : ContinuousOn (P.strength vert) P.region.carrier := by
  unfold Plasma.strength
  split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      hP.smooth_field.continuousOn
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      hP.smooth_field.continuousOn

theorem continuousOn_innerW (hP : P.IsEquilibrium) (hS : P.IsStraight vert L₀ L₁ H) {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {J : ℝ → ℝ} (hΨ : IsPlaneFamily vert L₀ H Ψ J) (y₀ : ℝ) :
    ContinuousOn (innerW P vert y₀ Ψ J) ((Icc 0 1 ×ˢ {u | height vert u ∈ Icc 0 H}) ×ˢ univ) := by
  have hR := hS.region_eq
  have h1 : MapsTo (fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => place vert y₀ (z.1.2, z.2.1))
      ((Icc 0 1 ×ˢ {u | height vert u ∈ Icc 0 H}) ×ˢ univ) P.region.carrier := fun z hz => by
    rw [hR, place_mem_iff]; exact hz.1.2
  have cΨ : Continuous fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => Ψ z.1.1 z.1.2 :=
    hΨ.contDiff.continuous.comp continuous_fst
  have cD : Continuous fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => fderiv ℝ (Ψ z.1.1) z.1.2 (0, 1) := by
    exact ((continuous_planeDeriv hΨ.toIsSheetFamily).comp continuous_fst)
  have p1 : Continuous fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => place vert y₀ (z.1.2, z.2.1) :=
    (continuous_place y₀).comp (by fun_prop)
  have p2 : Continuous fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => place vert y₀ (Ψ z.1.1 z.1.2, z.2.2.1) :=
    (continuous_place y₀).comp (cΨ.prodMk (by fun_prop))
  have cb := continuousOn_strength (vert := vert) hP
  have p3 : ContinuousOn (fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) =>
      axes vert (P.strength vert (place vert y₀ (z.1.2, z.2.1)) • (fderiv ℝ (Ψ z.1.1) z.1.2 (0, 1), z.2.2.2)))
      ((Icc 0 1 ×ˢ {u | height vert u ∈ Icc 0 H}) ×ˢ univ) :=
    (axes vert).continuous.comp_continuousOn ((cb.comp p1.continuousOn h1).smul
      (cD.prodMk (by fun_prop)).continuousOn)
  have p4 : Continuous fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => 1 + z.1.1 * (J z.1.2.2 - 1) := by
    have := hΨ.contDiff_jacobian.continuous
    fun_prop
  have m2 : MapsTo (fun z : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) => place vert y₀ (Ψ z.1.1 z.1.2, z.2.2.1))
      ((Icc 0 1 ×ˢ {u | height vert u ∈ Icc 0 H}) ×ˢ univ) P.region.carrier := fun z hz => by
    rw [hR, place_mem_iff]
    exact (hΨ.strip _ hz.1.1 _).2 hz.1.2
  unfold innerW
  exact hP.continuousOn_w_comp p1.continuousOn p2.continuousOn p3 p4.continuousOn h1 m2
    fun z hz => factor_pos (hΨ.jacobian_pos _) hz.1.1

/-- The part of the plane over which the integrals run. -/
@[expose] def planeBox (vert : Bool) (L₀ H q₀ : ℝ) : Set (ℝ × ℝ) := crossRange vert L₀ H q₀ ×ˢ alongRange vert L₀ H

theorem isCompact_planeBox (q₀ : ℝ) : IsCompact (planeBox vert L₀ H q₀) := by
  unfold planeBox crossRange alongRange
  cases vert <;> exact isCompact_Icc.prod isCompact_Icc

theorem planeBox_height {q₀ : ℝ} {u : ℝ × ℝ} (hu : u ∈ planeBox vert L₀ H q₀) : height vert u ∈ Icc 0 H := by
  cases vert
  · exact hu.1
  · exact hu.2

/-- In the ribbon the function `w` is close to its value for the plane map, uniformly. -/
theorem exists_innerW_close (hP : P.IsEquilibrium) (hS : P.IsStraight vert L₀ L₁ H) {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {J : ℝ → ℝ} (hΨ : IsPlaneFamily vert L₀ H Ψ J) (q₀ y₀ : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ c ∈ Icc (0 : ℝ) 1, ∀ u ∈ planeBox vert L₀ H q₀, ∀ y N k : ℝ, |y| ≤ r → |N| ≤ r → |k| ≤ r →
      innerW P vert y₀ Ψ J ((c, u), (y, N, k)) ≤ planeW P vert y₀ Ψ J c u + e := by
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ planeBox vert L₀ H q₀) ×ˢ (Metric.closedBall (0 : ℝ × ℝ × ℝ) 1)) :=
    (isCompact_Icc.prod (isCompact_planeBox q₀)).prod (isCompact_closedBall _ _)
  have hsub : (Icc (0 : ℝ) 1 ×ˢ planeBox vert L₀ H q₀) ×ˢ Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 ⊆
      (Icc 0 1 ×ˢ {u | height vert u ∈ Icc 0 H}) ×ˢ univ :=
    prod_mono (prod_mono subset_rfl fun u hu => planeBox_height hu) (subset_univ _)
  have hc := (continuousOn_innerW hP hS hΨ y₀).mono hsub
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) e he
  refine ⟨min 1 (r / 2), by positivity, fun c hc u hu y N k hy hN hk => ?_⟩
  have hn : ‖((y, N, k) : ℝ × ℝ × ℝ)‖ ≤ min 1 (r / 2) := by
    simp only [Prod.norm_def, Real.norm_eq_abs]
    exact max_le hy (max_le hN hk)
  have h1 := h ((c, u), (y, N, k)) ⟨⟨hc, hu⟩, by simpa using hn.trans (min_le_left _ _)⟩
    ((c, u), (0, 0, 0)) ⟨⟨hc, hu⟩, by simp⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have : ((y, N, k) : ℝ × ℝ × ℝ) - (0, 0, 0) = (y, N, k) := by simp
      rw [this]
      exact lt_of_le_of_lt (hn.trans (min_le_right _ _)) (by linarith))
  rw [innerW_zero, Real.dist_eq] at h1
  linarith [(abs_lt.1 h1).2]

theorem continuousOn_planeW (hP : P.IsEquilibrium) (hS : P.IsStraight vert L₀ L₁ H) {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {J : ℝ → ℝ} (hΨ : IsPlaneFamily vert L₀ H Ψ J) (q₀ y₀ : ℝ) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => planeW P vert y₀ Ψ J z.1 z.2) (Icc 0 1 ×ˢ planeBox vert L₀ H q₀) :=
  (continuousOn_innerW hP hS hΨ y₀).comp (f := fun z : ℝ × (ℝ × ℝ) => (z, ((0 : ℝ), (0 : ℝ), (0 : ℝ))))
    (by fun_prop) fun z hz => ⟨⟨hz.1, planeBox_height (hz.2 : z.2 ∈ planeBox vert L₀ H q₀)⟩, mem_univ _⟩

/-- The energy density of a local family is continuous on the layer. -/
theorem continuousOn_localW (hP : P.IsEquilibrium) (hS : P.IsStraight vert L₀ L₁ H) {y₀ y₁ : ℝ}
    {F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hF : IsLocalMotion vert L₀ H y₁ F) (t : ℝ) :
    ContinuousOn (localW P vert y₀ (F t)) {p | height vert p.1 ∈ Icc 0 H} := by
  have hR := hS.region_eq
  have hs : ContDiff ℝ ∞ (F t) := hF.contDiff.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hd : Continuous (fderiv ℝ (F t)) := hs.continuous_fderiv (by simp)
  have h1 : MapsTo (place vert y₀) {p | height vert p.1 ∈ Icc 0 H} P.region.carrier := fun p hp => by
    rw [hR, place_mem_iff]; exact hp
  have p3 : ContinuousOn (fun p => axes vert (P.strength vert (place vert y₀ p) • fderiv ℝ (F t) p ((0, 1), 0)))
      {p | height vert p.1 ∈ Icc 0 H} :=
    (axes vert).continuous.comp_continuousOn
      (((continuousOn_strength hP).comp (continuous_place y₀).continuousOn h1).smul
        (hd.clm_apply continuous_const).continuousOn)
  have p4 : Continuous fun p => (fderiv ℝ (F t) p).det := ContinuousLinearMap.continuous_det.comp hd
  have p2 : Continuous fun p => place vert y₀ (F t p) := (continuous_place y₀).comp hs.continuous
  have m2 : MapsTo (fun p => place vert y₀ (F t p)) {p | height vert p.1 ∈ Icc 0 H} P.region.carrier :=
    fun p hp => by
      rw [hR, place_mem_iff]
      exact (hF.strip t p).2 hp
  unfold localW
  exact hP.continuousOn_w_comp (continuous_place y₀).continuousOn p2.continuousOn p3 p4.continuousOn h1 m2
    fun p _ => hF.det_pos t p

/-- The value of `localW` for the ribbon map in the ribbon. -/
theorem localW_ribbon_core {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₀ y₁ y₂ : ℝ}
    (hΨ : IsSheetFamily Ψ J) (hκ : IsCutoff κ χ y₁ y₂) (hh : ContDiff ℝ ∞ h) (hh0 : ∀ q, 0 < h q)
    (hhy : ∀ q, h q < y₁) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ} {y : ℝ} (hy : |y| ≤ h u.1) :
    localW P vert y₀ (ribbon Ψ J h κ χ τ) (u, y) = innerW P vert y₀ Ψ J ((τ * κ (y / h u.1), u), (y,
      (ribbon Ψ J h κ χ τ (u, y)).2,
      fderiv ℝ (fun v : ℝ × ℝ => y / h u.1 * h v.1 + sheetShift Ψ J h κ τ v (y / h u.1))
        (Ψ (τ * κ (y / h u.1)) u) (fderiv ℝ (Ψ (τ * κ (y / h u.1))) u (0, 1)))) := by
  have h1 := ribbon_det_core hΨ hκ hh hh0 hhy hτ hy
  have h2 := ribbon_deriv_core hΨ hκ hh hh0 hhy hτ hy
  simp only at h2
  rw [localW, h1, h2]
  rfl

end PlasmaEnergy
