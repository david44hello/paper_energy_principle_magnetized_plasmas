-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LemmaOne
public import PlasmaEnergy.Layer
public import PlasmaEnergy.Enthalpy

public section

/-!
# Theorem 4 (a): an atmosphere in a horizontal field
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

/-- A layer cell lies in the image of a compact coordinate box. -/
private theorem stratified_cell_bounded {L₀ L₁ H : ℝ} {held : Set Space} :
    Bornology.IsBounded (layer L₀ L₁ H held).cell := by
  let F : (Fin 3 → ℝ) → Space := fun x =>
    x 0 • EuclideanSpace.single 0 1 +
      x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single 2 1
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hK : IsCompact (F '' Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H]) :=
    isCompact_Icc.image hF
  apply hK.isBounded.subset
  intro a ha
  rcases mem_layer_cell.mp ha with
    ⟨⟨ha₀, hb₀⟩, ⟨ha₁, hb₁⟩, ha₂, hb₂⟩
  refine ⟨fun i => a i, ?_, ?_⟩
  · constructor
    · intro i
      fin_cases i
      · exact ha₀
      · exact ha₁
      · exact ha₂
    · intro i
      fin_cases i
      · exact le_of_lt hb₀
      · exact le_of_lt hb₁
      · exact hb₂
  · ext i
    fin_cases i <;> simp [F]

/-- The ideal-gas state equation expresses the change of internal energy in terms of
the initial pressure and the relative change of volume. -/
private theorem stratified_ideal_energy_change {g : Gas} {γ r p₀ s₀ J : ℝ}
    (hγ : 1 < γ) (hg : g.IsIdeal γ) (hr : 0 < r)
    (hstate : p₀ = g.pressure (1 / r) s₀) (hJ : 0 < J) :
    r * (g.energy (J / r) s₀ - g.energy (1 / r) s₀) =
      p₀ * (J ^ (1 - γ) - 1) / (γ - 1) := by
  rcases hg with ⟨k, _, hk⟩
  have hV : 0 < 1 / r := one_div_pos.mpr hr
  have hγne : γ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hγ)
  have hlocal :
      (fun V : ℝ => g.energy V s₀) =ᶠ[nhds (1 / r)]
        (fun V : ℝ => k s₀ * V ^ (1 - γ) / (γ - 1)) := by
    filter_upwards [Ioi_mem_nhds hV] with V hVpos
    exact hk V hVpos s₀
  have hd :
      HasDerivAt
        (fun V : ℝ => k s₀ * V ^ (1 - γ) / (γ - 1))
        (k s₀ * ((1 - γ) * (1 / r) ^ ((1 - γ) - 1)) / (γ - 1))
        (1 / r) := by
    exact
      ((Real.hasDerivAt_rpow_const
        (x := 1 / r) (p := 1 - γ)
        (Or.inl (ne_of_gt hV))).const_mul (k s₀)).div_const (γ - 1)
  have hderiv :
      deriv (fun V : ℝ => g.energy V s₀) (1 / r) =
        k s₀ * ((1 - γ) * (1 / r) ^ ((1 - γ) - 1)) / (γ - 1) :=
    (hd.congr_of_eventuallyEq hlocal).deriv
  have hpform : p₀ = k s₀ * (1 / r) ^ (-γ) := by
    rw [hstate, Gas.pressure, hderiv]
    rw [show (1 - γ) - 1 = -γ by ring]
    field_simp [hγne, ne_of_gt hr] <;> ring
  have hpower :
      (1 / r) ^ (1 - γ) = (1 / r) * (1 / r) ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hV, Real.rpow_one]
  have hpowJ :
      (J / r) ^ (1 - γ) =
        J ^ (1 - γ) * (1 / r) ^ (1 - γ) := by
    rw [show J / r = J * (1 / r) by ring]
    exact Real.mul_rpow (le_of_lt hJ) (le_of_lt hV)
  rw [hk (J / r) (div_pos hJ hr) s₀, hk (1 / r) hV s₀, hpowJ]
  simp only [hpower, hpform]
  field_simp [ne_of_gt hr, hγne] <;> ring

/-- Completing the magnetic square separates a linear term from a nonnegative square. -/
private theorem stratified_w_square_completion (P : Plasma) (a x v : Space) (J : ℝ)
    (hJ : 0 < J) :
    P.w a x v J =
      inner ℝ (P.field a) (v - P.field a) +
        ‖v - J • P.field a‖ ^ 2 / (2 * J) +
        (P.density a *
            (P.gas.energy (J / P.density a) (P.entropy a) -
              P.gas.energy (1 / P.density a) (P.entropy a)) +
          P.density a * (P.potential x - P.potential a) +
          (P.totalPressure x - ‖P.field a‖ ^ 2 / 2) * J - P.pressure a) := by
  simp only [Plasma.w, Plasma.totalPressure]
  rw [norm_sub_sq_real]
  simp only [inner_sub_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  simp only [real_inner_comm v (P.field a)]
  field_simp [ne_of_gt hJ] <;> ring

/-- The moved-pressure condition makes the thermodynamic and gravitational remainder
nonnegative for every positive Jacobian. -/
private theorem stratified_tube_nonneg {γ gr : ℝ} {p ρ : ℝ → ℝ}
    {b : ℝ → Space} {a z J : ℝ} (hγ : 1 < γ) (hp : 0 < p a)
    (hJ : 0 < J)
    (hG : movedPressure γ gr p ρ a z + ‖b a‖ ^ 2 / 2 ≤
      p z + ‖b z‖ ^ 2 / 2) :
    0 ≤ p a * (J ^ (1 - γ) - 1) / (γ - 1) +
      ρ a * gr * (z - a) +
      (p z + ‖b z‖ ^ 2 / 2 - ‖b a‖ ^ 2 / 2) * J - p a := by
  have hbase :
      1 + (γ - 1) / γ * ((-(ρ a * gr * (z - a))) / p a) =
        1 - (γ - 1) / γ * (ρ a * gr * (z - a) / p a) := by
    ring
  have hbound :
      p a *
          (max 0
            (1 + (γ - 1) / γ * ((-(ρ a * gr * (z - a))) / p a))) ^
            (γ / (γ - 1)) ≤
        p z + ‖b z‖ ^ 2 / 2 - ‖b a‖ ^ 2 / 2 := by
    rw [hbase]
    simpa only [movedPressure] using (le_sub_iff_add_le.mpr hG)
  have ht := Enthalpy.tube_nonneg hγ hp hJ hbound
  linarith only [ht]

/-- Along a horizontal coordinate direction, a height-dependent field is constant,
so only the displacement contributes to the derivative of its flux. -/
private theorem stratified_horizontal_flux_derivative
    {b : ℝ → Space} {X : Space → Space} {a : Space} {i : Fin 3}
    (hi : i ≠ 2)
    (hB : DifferentiableAt ℝ (fun q : Space => b (q 2)) a)
    (hX : DifferentiableAt ℝ X a) :
    fderiv ℝ
        (fun q : Space => b (q 2) i * inner ℝ (b (q 2)) (X q - q))
        a (EuclideanSpace.single i 1) =
      b (a 2) i * inner ℝ (b (a 2))
        (fderiv ℝ X a (EuclideanSpace.single i 1) -
          EuclideanSpace.single i 1) := by
  let e : Space := EuclideanSpace.single i 1
  let c : ℝ → Space := fun t => a + t • e
  let F : Space → ℝ := fun q =>
    b (q 2) i * inner ℝ (b (q 2)) (X q - q)
  have hF : DifferentiableAt ℝ F a :=
    ((differentiableAt_euclidean.mp hB) i).mul
      (hB.inner ℝ (hX.sub differentiableAt_id))
  have hc : HasDerivAt c e 0 := by
    have hc' :=
      (hasDerivAt_const (0 : ℝ) a).add
        ((hasDerivAt_id (0 : ℝ)).smul_const e)
    change HasDerivAt c (0 + 1 • e) 0 at hc'
    simpa only [zero_add, one_smul] using hc'
  have hc₀ : c 0 = a := by
    simp [c]
  have hheight (t : ℝ) : c t 2 = a 2 := by
    simp [c, e, hi, Ne.symm hi]
  have hFcurve : HasDerivAt (F ∘ c) (fderiv ℝ F a e) 0 := by
    have hFa : HasFDerivAt F (fderiv ℝ F a) (c 0) := by
      rw [hc₀]
      exact hF.hasFDerivAt
    exact hFa.comp_hasDerivAt 0 hc
  have hXcurve : HasDerivAt (X ∘ c) (fderiv ℝ X a e) 0 := by
    have hXa : HasFDerivAt X (fderiv ℝ X a) (c 0) := by
      rw [hc₀]
      exact hX.hasFDerivAt
    exact hXa.comp_hasDerivAt 0 hc
  have hξcurve :
      HasDerivAt (fun t : ℝ => X (c t) - c t)
        (fderiv ℝ X a e - e) 0 :=
    hXcurve.sub hc
  have hlinear :
      HasDerivAt
        (fun t : ℝ =>
          b (a 2) i * inner ℝ (b (a 2)) (X (c t) - c t))
        (b (a 2) i * inner ℝ (b (a 2)) (fderiv ℝ X a e - e)) 0 := by
    have hinner :=
      (hasDerivAt_const (0 : ℝ) (b (a 2))).inner ℝ hξcurve
    simpa using hinner.const_mul (b (a 2) i)
  have hsame :
      F ∘ c =
        (fun t : ℝ =>
          b (a 2) i * inner ℝ (b (a 2)) (X (c t) - c t)) := by
    funext t
    change
      b ((c t) 2) i * inner ℝ (b ((c t) 2)) (X (c t) - c t) =
        b (a 2) i * inner ℝ (b (a 2)) (X (c t) - c t)
    rw [hheight t]
  rw [hsame] at hFcurve
  exact hFcurve.unique hlinear

/-- A horizontal height-dependent field pairs with a periodic displacement derivative
to give a linear term whose integral over a cell vanishes. -/
private theorem stratified_horizontal_linear_integral
    {L₀ L₁ H : ℝ} {b : ℝ → Space} {X : Space → Space}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    (hb : ∀ z ∈ Icc 0 H, b z 2 = 0)
    (hsmooth : SmoothUpTo (layer L₀ L₁ H ∅).carrier (fun a => b (a 2)))
    (hX : (layer L₀ L₁ H ∅).IsPlasmaMap X) :
    (∫ a in (layer L₀ L₁ H ∅).cell,
      inner ℝ (b (a 2))
        (fderiv ℝ X a (b (a 2)) - b (a 2))) = 0 := by
  let B : Space → Space := fun a => b (a 2)
  let e : Fin 3 → Space := fun i => EuclideanSpace.single i 1
  let f : Fin 3 → Space → ℝ := fun i a =>
    B a i * inner ℝ (B a) (X a - a)
  let q : Fin 3 → Space → ℝ := fun i a =>
    B a i * inner ℝ (B a) (fderiv ℝ X a (e i) - e i)
  have hreg : (layer L₀ L₁ H ∅).IsRegular :=
    layer_isRegular h₀ h₁ hH isClosed_empty (empty_subset _) (by simp)
  have hcontB : ContinuousOn B (layer L₀ L₁ H ∅).carrier :=
    hsmooth.continuousOn
  have hf (i : Fin 3) :
      ∀ a ∈ (layer L₀ L₁ H ∅).carrier, ContDiffAt ℝ 1 (f i) a := by
    intro a ha
    have hBa : ContDiffAt ℝ 1 B a :=
      (hsmooth.contDiffAt ha).of_le (by simp)
    have hXa : ContDiffAt ℝ 1 X a :=
      (hX.smooth.contDiffAt ha).of_le (by simp)
    exact ((contDiffAt_euclidean.mp hBa) i).mul
      (hBa.inner ℝ (hXa.sub contDiffAt_id))
  have hderiv (i : Fin 3) (hi : i ≠ 2) (a : Space)
      (ha : a ∈ (layer L₀ L₁ H ∅).carrier) :
      fderiv ℝ (f i) a (e i) = q i a := by
    simpa only [f, q, B, e] using
      stratified_horizontal_flux_derivative (a := a) hi
        (hsmooth.differentiableAt ha) (hX.smooth.differentiableAt ha)
  have hqcont (i : Fin 3) :
      ContinuousOn (q i) (layer L₀ L₁ H ∅).carrier := by
    have hcoord :
        ContinuousOn (fun a => B a i) (layer L₀ L₁ H ∅).carrier := by
      intro a ha
      exact
        ((contDiffAt_euclidean.mp (hsmooth.contDiffAt ha)) i).continuousAt.continuousWithinAt
    have hDX :
        ContinuousOn (fun a => fderiv ℝ X a (e i))
          (layer L₀ L₁ H ∅).carrier :=
      hX.smooth.continuousOn_fderiv.clm_apply continuousOn_const
    have hdisp :
        ContinuousOn (fun a => fderiv ℝ X a (e i) - e i)
          (layer L₀ L₁ H ∅).carrier :=
      hDX.sub continuousOn_const
    exact hcoord.mul (hcontB.inner hdisp)
  have hface (i : Fin 3) (hi : i ≠ 2)
      (hp :
        EuclideanSpace.single i ((![L₀, L₁, H] : Fin 3 → ℝ) i) ∈
          (layer L₀ L₁ H ∅).periods) :
      ∀ a ∈ (layer L₀ L₁ H ∅).carrier, a i = 0 →
        f i (a + EuclideanSpace.single i ((![L₀, L₁, H] : Fin 3 → ℝ) i)) =
          f i a := by
    intro a ha _
    let t : Space :=
      EuclideanSpace.single i ((![L₀, L₁, H] : Fin 3 → ℝ) i)
    have ht₂ : t 2 = 0 := by
      simp [t, hi, Ne.symm hi]
    have hheight : (a + t) 2 = a 2 := by
      simp [ht₂]
    have hdisp : X (a + t) - (a + t) = X a - a := by
      rw [hX.periodic a ha t hp]
      abel
    change
      b ((a + t) 2) i * inner ℝ (b ((a + t) 2)) (X (a + t) - (a + t)) =
        b (a 2) i * inner ℝ (b (a 2)) (X a - a)
    rw [hheight, hdisp]
  have hqzero (i : Fin 3) (hi : i ≠ 2)
      (hp :
        EuclideanSpace.single i ((![L₀, L₁, H] : Fin 3 → ℝ) i) ∈
          (layer L₀ L₁ H ∅).periods) :
      (∫ a in (layer L₀ L₁ H ∅).cell, q i a) = 0 := by
    calc
      (∫ a in (layer L₀ L₁ H ∅).cell, q i a) =
          ∫ a in (layer L₀ L₁ H ∅).cell, fderiv ℝ (f i) a (e i) := by
        apply setIntegral_congr_fun hreg.measurableSet_cell
        intro a ha
        exact (hderiv i hi a (hreg.cell_subset ha)).symm
      _ = 0 :=
        integral_partial_eq_zero (le_of_lt h₀) (le_of_lt h₁) (le_of_lt hH)
          i (hf i) (hface i hi hp)
  have hp₀ :
      EuclideanSpace.single (0 : Fin 3) ((![L₀, L₁, H] : Fin 3 → ℝ) 0) ∈
        (layer L₀ L₁ H ∅).periods := by
    apply mem_layer_periods.mpr
    refine ⟨1, 0, ?_⟩
    ext i
    fin_cases i <;> simp
  have hp₁ :
      EuclideanSpace.single (1 : Fin 3) ((![L₀, L₁, H] : Fin 3 → ℝ) 1) ∈
        (layer L₀ L₁ H ∅).periods := by
    apply mem_layer_periods.mpr
    refine ⟨0, 1, ?_⟩
    ext i
    fin_cases i <;> simp
  have hsum (a : Space) (ha : a ∈ (layer L₀ L₁ H ∅).carrier) :
      inner ℝ (B a) (fderiv ℝ X a (B a) - B a) = q 0 a + q 1 a := by
    have hBa₂ : B a 2 = 0 :=
      hb (a 2) (mem_layer_carrier.mp ha)
    have hdecomp : B a = B a 0 • e 0 + B a 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e, hBa₂]
    have hv :
        fderiv ℝ X a (B a) - B a =
          B a 0 • (fderiv ℝ X a (e 0) - e 0) +
            B a 1 • (fderiv ℝ X a (e 1) - e 1) := by
      calc
        fderiv ℝ X a (B a) - B a =
            fderiv ℝ X a (B a 0 • e 0 + B a 1 • e 1) -
              (B a 0 • e 0 + B a 1 • e 1) :=
          congrArg (fun y : Space => fderiv ℝ X a y - y) hdecomp
        _ = _ := by
          simp only [map_add, map_smul, smul_sub]
          abel
    change
      inner ℝ (B a) (fderiv ℝ X a (B a) - B a) =
        B a 0 * inner ℝ (B a) (fderiv ℝ X a (e 0) - e 0) +
          B a 1 * inner ℝ (B a) (fderiv ℝ X a (e 1) - e 1)
    rw [hv, inner_add_right, inner_smul_right, inner_smul_right]
  change
    (∫ a in (layer L₀ L₁ H ∅).cell,
      inner ℝ (B a) (fderiv ℝ X a (B a) - B a)) = 0
  calc
    (∫ a in (layer L₀ L₁ H ∅).cell,
        inner ℝ (B a) (fderiv ℝ X a (B a) - B a)) =
        ∫ a in (layer L₀ L₁ H ∅).cell, (q 0 a + q 1 a) := by
      apply setIntegral_congr_fun hreg.measurableSet_cell
      intro a ha
      exact hsum a (hreg.cell_subset ha)
    _ = (∫ a in (layer L₀ L₁ H ∅).cell, q 0 a) +
        ∫ a in (layer L₀ L₁ H ∅).cell, q 1 a :=
      integral_add (integrableOn_cell (hqcont 0)) (integrableOn_cell (hqcont 1))
    _ = 0 := by
      rw [hqzero 0 (by decide) hp₀, hqzero 1 (by decide) hp₁, add_zero]

/-- **Theorem 4 (a).** Let an ideal gas with `γ > 1` be in equilibrium in constant gravity that points downwards
(`gr > 0`) and in a horizontal field, whose strength and direction may change with height. If
`p_a(z) + B₀(a)²/2 ≤ P₀(z)` for all heights `a`, `z`, the layer is an absolute minimum for all periods. -/
theorem stratified_isMinimum {g : Gas} {s p ρ : ℝ → ℝ} {b : ℝ → Space} {γ gr H L₀ L₁ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (hH : 0 < H) (hγ : 1 < γ) (hgr : 0 < gr) (hg : g.IsIdeal γ)
    (hP : (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium) (hb : ∀ z ∈ Icc 0 H, b z 2 = 0)
    (hG : ∀ a ∈ Icc 0 H, ∀ z ∈ Icc 0 H, movedPressure γ gr p ρ a z + ‖b a‖ ^ 2 / 2 ≤ p z + ‖b z‖ ^ 2 / 2) :
    (stratified g s p ρ b gr H L₀ L₁).IsMinimum := by
  let P : Plasma := stratified g s p ρ b gr H L₀ L₁
  have hPE : P.IsEquilibrium := hP
  change P.IsMinimum
  intro X hX
  have hmap : P.region.IsPlasmaMap X := hX.1
  let ℓ : Space → ℝ := fun a =>
    inner ℝ (P.field a) (fderiv ℝ X a (P.field a) - P.field a)
  let W : Space → ℝ := fun a =>
    P.w a (X a) (fderiv ℝ X a (P.field a)) (fderiv ℝ X a).det
  have hbounded : Bornology.IsBounded P.region.cell :=
    stratified_cell_bounded (L₀ := L₀) (L₁ := L₁) (H := H) (held := ∅)
  have hcontL : ContinuousOn ℓ P.region.carrier := by
    have hB := hPE.smooth_field.continuousOn
    have hDX := hmap.smooth.continuousOn_fderiv
    exact hB.inner ((hDX.clm_apply hB).sub hB)
  have hLI : IntegrableOn ℓ P.region.cell :=
    hPE.region_regular.integrableOn_cell hbounded hcontL
  have hWI : IntegrableOn W P.region.cell :=
    hPE.region_regular.integrableOn_cell hbounded (hPE.continuousOn_w hmap)
  have hLzero : (∫ a in P.region.cell, ℓ a) = 0 :=
    stratified_horizontal_linear_integral h₀ h₁ hH hb hPE.smooth_field hmap
  have hpoint : ∀ a ∈ P.region.carrier, ℓ a ≤ W a := by
    intro a ha
    let J : ℝ := (fderiv ℝ X a).det
    let v : Space := fderiv ℝ X a (P.field a)
    have hJ : 0 < J := hmap.det_pos a ha
    have hρ : 0 < ρ (a 2) := hPE.density_pos a ha
    have hp : 0 < p (a 2) := hPE.pressure_pos a ha
    have hstate :
        p (a 2) = g.pressure (1 / ρ (a 2)) (s (a 2)) :=
      hPE.state a ha
    have hgas := stratified_ideal_energy_change hγ hg hρ hstate hJ
    have haa : a 2 ∈ Icc 0 H := mem_layer_carrier.mp ha
    have hxa : X a 2 ∈ Icc 0 H :=
      mem_layer_carrier.mp (hmap.bijOn.mapsTo ha)
    have htube := stratified_tube_nonneg hγ hp hJ
      (hG (a 2) haa (X a 2) hxa)
    let R : ℝ :=
      P.density a *
          (P.gas.energy (J / P.density a) (P.entropy a) -
            P.gas.energy (1 / P.density a) (P.entropy a)) +
        P.density a * (P.potential (X a) - P.potential a) +
        (P.totalPressure (X a) - ‖P.field a‖ ^ 2 / 2) * J - P.pressure a
    have hR : 0 ≤ R := by
      change 0 ≤
        ρ (a 2) *
            (g.energy (J / ρ (a 2)) (s (a 2)) -
              g.energy (1 / ρ (a 2)) (s (a 2))) +
          ρ (a 2) * (gr * X a 2 - gr * a 2) +
          (p (X a 2) + ‖b (X a 2)‖ ^ 2 / 2 -
            ‖b (a 2)‖ ^ 2 / 2) * J - p (a 2)
      rw [hgas]
      convert htube using 1 <;> ring
    have hsquare : 0 ≤ ‖v - J • P.field a‖ ^ 2 / (2 * J) :=
      div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (by norm_num) hJ))
    have hsplit :
        W a = ℓ a + ‖v - J • P.field a‖ ^ 2 / (2 * J) + R :=
      stratified_w_square_completion P a (X a) v J hJ
    rw [hsplit]
    linarith only [hsquare, hR]
  apply sub_nonneg.mp
  rw [hPE.energy_sub_energy_id hbounded hmap]
  change 0 ≤ ∫ a in P.region.cell, W a
  calc
    0 = ∫ a in P.region.cell, ℓ a := hLzero.symm
    _ ≤ ∫ a in P.region.cell, W a := by
      apply integral_mono_ae hLI hWI
      filter_upwards [ae_restrict_mem hPE.region_regular.measurableSet_cell] with a ha
      exact hpoint a (hPE.region_regular.cell_subset ha)

end PlasmaEnergy
