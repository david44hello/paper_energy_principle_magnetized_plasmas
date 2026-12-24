-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Drain
public import PlasmaEnergy.Example

public section

/-!
# The isothermal atmospheres exist

Corollary 6, Proposition 7 and the linear stability of Section 4 speak about isothermal atmospheres in equilibrium. Here the
gas with `p = exp(s) ρ^γ` and a linear entropy gives such an equilibrium, for all constants of these theorems.
-/

open scoped ContDiff Gradient
open MeasureTheory Set

namespace PlasmaEnergy

/-- The entropy of the isothermal atmosphere for the gas `idealGas γ`. -/
@[expose] noncomputable def atmosphereEntropy (γ p₁ ρ₁ z : ℝ) : ℝ := Real.log (p₁ / ρ₁ ^ γ) + (γ - 1) * z

namespace Equilibria

variable {γ b p₁ ρ₁ L₀ L₁ : ℝ}

private theorem height_isOpenMap : IsOpenMap fun a : Space => a 2 := by
  have h : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) := fun t =>
    ⟨EuclideanSpace.single 2 t, by simp⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).isOpenMap h

private theorem height_continuous : Continuous fun a : Space => a 2 := by fun_prop

private theorem carrier_eq : (halfSpace L₀ L₁).carrier = (fun a : Space => a 2) ⁻¹' Ici 0 := rfl

private theorem mem_periods {p : Space} (hp : p ∈ (halfSpace L₀ L₁).periods) :
    ∃ m n : ℤ, p = !₂[m * L₀, n * L₁, 0] :=
  mem_layer_periods (H := 1) (held := ∅).1 hp

/-- The half space is a regular region. -/
theorem halfSpace_isRegular (h₀ : 0 < L₀) (h₁ : 0 < L₁) : (halfSpace L₀ L₁).IsRegular where
  isClosed := isClosed_Ici.preimage height_continuous
  closure_interior := by
    rw [carrier_eq, ← height_isOpenMap.preimage_interior_eq_interior_preimage height_continuous,
      ← height_isOpenMap.preimage_closure_eq_closure_preimage height_continuous, interior_Ici, closure_Ioi]
  volume_frontier := by
    have h : Convex ℝ (halfSpace L₀ L₁).carrier := (convex_Ici (0 : ℝ)).is_linear_preimage (f := fun a : Space => a 2)
      ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    exact h.addHaar_frontier _
  add_mem := by
    intro a ha p hp
    obtain ⟨m, n, rfl⟩ := mem_periods hp
    simpa [carrier_eq] using ha
  countable_periods := by
    refine (countable_range fun q : ℤ × ℤ => (!₂[q.1 * L₀, q.2 * L₁, 0] : Space)).mono ?_
    intro p hp
    obtain ⟨m, n, rfl⟩ := mem_periods hp
    exact ⟨(m, n), rfl⟩
  measurableSet_cell := by
    have hm : ∀ i : Fin 3, Measurable fun a : Space => a i := fun i => by fun_prop
    exact ((measurableSet_le measurable_const (hm 0)).inter (measurableSet_lt (hm 0) measurable_const)).inter
      (((measurableSet_le measurable_const (hm 1)).inter (measurableSet_lt (hm 1) measurable_const)).inter
        (measurableSet_le measurable_const (hm 2)))
  cell_subset := fun a ha => ha.2.2
  existsUnique_cell := by
    intro a ha
    obtain ⟨p, ⟨hp, hc⟩, hu⟩ := (layer_isRegular (H := a 2 + 1) h₀ h₁ (by linarith [show 0 ≤ a 2 from ha]) isClosed_empty
      (empty_subset _) (by simp)).existsUnique_cell a ⟨ha, by linarith⟩
    refine ⟨p, ⟨hp, hc.1, hc.2.1, hc.2.2.1⟩, fun p' ⟨hp', hc'⟩ => hu p' ⟨hp', hc'.1, hc'.2.1, hc'.2.2, ?_⟩⟩
    obtain ⟨m, n, rfl⟩ := mem_periods hp'
    simp
  isClosed_held := isClosed_empty
  held_subset := empty_subset _
  held_add_mem := fun a ha => ha.elim

/-- The derivative of a function of the height in a horizontal direction is zero. -/
private theorem fderiv_height_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {a v : Space}
    (hf : DifferentiableAt ℝ (fun a : Space => f (a 2)) a) (hv : v 2 = 0) : fderiv ℝ (fun a : Space => f (a 2)) a v = 0 := by
  rw [← hf.lineDeriv_eq_fderiv, lineDeriv]
  simp [hv]

end Equilibria

open Equilibria in
/-- The isothermal atmosphere without an upper plate exists, for all `γ > 1`, `b`, `p₁`, `ρ₁ > 0` and all periods. -/
theorem openAtmosphere_isEquilibrium {γ b p₁ ρ₁ L₀ L₁ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (hp : 0 < p₁) (hρ : 0 < ρ₁)
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) :
    (openAtmosphere (idealGas γ) (atmosphereEntropy γ p₁ ρ₁) b p₁ ρ₁ L₀ L₁).IsEquilibrium := by
  set P := openAtmosphere (idealGas γ) (atmosphereEntropy γ p₁ ρ₁) b p₁ ρ₁ L₀ L₁ with hPdef
  have hB : ContDiff ℝ ∞ P.field := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [hPdef, openAtmosphere, isothermal, stratified] <;> fun_prop
  have hB1 : ∀ a v : Space, v 2 = 0 → fderiv ℝ P.field a v = 0 := fun a v hv =>
    fderiv_height_eq_zero (f := fun z => !₂[√(2 * b * p₁) * Real.exp (-z / 2), 0, 0])
      (hB.differentiable (by simp) a) hv
  have hBi : ∀ (a v : Space) (i : Fin 3), i ≠ 0 → fderiv ℝ P.field a v i = 0 := by
    intro a v i hi
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp a (hB.differentiable (by simp) a).hasFDerivAt
    have h2 : (fun x => P.field x i) = fun _ => 0 := by
      funext x; fin_cases i <;> simp_all [openAtmosphere, isothermal, stratified]
    have h3 : fderiv ℝ (fun x => P.field x i) a v = fderiv ℝ P.field a v i :=
      congrArg (fun M : Space →L[ℝ] ℝ => M v) h1.fderiv
    rw [← h3, h2]; simp
  refine ⟨⟨halfSpace_isRegular h₀ h₁, hB.smoothUpTo _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, idealGas_isRegular hγ, ?_, ?_⟩
  · refine ContDiff.smoothUpTo ?_ _; simp only [hPdef, openAtmosphere, isothermal, stratified]; fun_prop
  · refine ContDiff.smoothUpTo ?_ _; simp only [hPdef, openAtmosphere, isothermal, stratified]; fun_prop
  · refine ContDiff.smoothUpTo ?_ _; simp only [hPdef, openAtmosphere, isothermal, stratified, atmosphereEntropy]; fun_prop
  · refine ContDiff.smoothUpTo ?_ _; simp only [hPdef, openAtmosphere, isothermal, stratified]; fun_prop
  · intro a _ p hp'
    obtain ⟨m, n, rfl⟩ := mem_layer_periods (H := 1) (held := ∅).1 hp'
    simp [hPdef, openAtmosphere, isothermal, stratified]
  · intro a _
    simp only [hPdef, openAtmosphere, isothermal, stratified]; positivity
  · intro a _
    rw [FieldFlow.trace_eq, Fin.sum_univ_three, hB1 a (EuclideanSpace.single 0 1) (by simp), hBi _ _ 1 (by decide),
      hBi _ _ 2 (by decide)]
    simp
  · intro a _
    have h1 : fderiv ℝ P.field a (P.field a) = 0 :=
      hB1 a _ (by simp [hPdef, openAtmosphere, isothermal, stratified])
    have h2 : P.totalPressure = fun a => (1 + b) * p₁ * Real.exp (-a 2) := by
      funext x
      have h3 : ‖P.field x‖ ^ 2 / 2 = b * (p₁ * Real.exp (-x 2)) := Isothermal.norm_field_sq hb hp (x 2)
      rw [Plasma.totalPressure, h3]
      change p₁ * Real.exp (-x 2) + _ = _
      ring
    have h4 : HasFDerivAt (fun a : Space => a 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) a :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
    have h5 : fderiv ℝ P.totalPressure a = (-((1 + b) * p₁ * Real.exp (-a 2))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) := by
      rw [h2, (h4.fun_neg.exp.const_mul ((1 + b) * p₁)).fderiv]
      ext v; simp; ring
    have h6 : fderiv ℝ P.potential a = ((1 + b) * p₁ / ρ₁) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ) := by
      have : P.potential = fun a => (1 + b) * p₁ / ρ₁ * a 2 := rfl
      rw [this, (h4.const_mul _).fderiv]
    rw [h1, gradient, gradient, h5, h6, map_smul, map_smul, sub_zero, smul_smul, ← add_smul]
    have h7 : -((1 + b) * p₁ * Real.exp (-a 2)) + P.density a * ((1 + b) * p₁ / ρ₁) = 0 := by
      simp only [hPdef, openAtmosphere, isothermal, stratified]; field_simp; ring
    rw [h7, zero_smul]
  · intro a ha
    have h2 : a 2 = 0 := by
      have := ha.1
      rw [show P.region.carrier = (fun a : Space => a 2) ⁻¹' Ici 0 from rfl,
        ← height_isOpenMap.preimage_frontier_eq_frontier_preimage height_continuous, frontier_Ici] at this
      exact this
    have h3 : ∀ t : ℝ, (a + t • P.field a) 2 = a 2 := fun t => by simp [hPdef, openAtmosphere, isothermal, stratified]
    refine ⟨1, one_pos, fun t => a + t • P.field a, by simp, fun t _ => ⟨?_, ?_⟩⟩
    · have h4 : P.field (a + t • P.field a) = P.field a := by
        change (fun z => (!₂[√(2 * b * p₁) * Real.exp (-z / 2), 0, 0] : Space)) ((a + t • P.field a) 2) = _
        rw [h3 t]; rfl
      rw [h4]
      simpa using ((hasDerivAt_id t).smul_const (P.field a)).const_add a
    · change 0 ≤ (a + t • P.field a) 2
      rw [h3 t, h2]
  · intro a _
    simp only [hPdef, openAtmosphere, isothermal, stratified]; positivity
  · intro a _
    simp only [hPdef, openAtmosphere, isothermal, stratified, atmosphereEntropy]
    rw [idealGas_pressure hγ (by positivity), Real.exp_add, Real.exp_log (by positivity), one_div,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, Real.mul_rpow hρ.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    have h1 : Real.exp (-a 2) = Real.exp ((γ - 1) * a 2) * Real.exp (-a 2 * γ) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have h2 : ρ₁ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
    field_simp

/-- The isothermal atmosphere between two plates exists, for all `γ > 1`, `b`, `p₁`, `ρ₁ > 0`, every thickness and all
periods. -/
theorem isothermal_isEquilibrium {γ b p₁ ρ₁ H L₀ L₁ : ℝ} (hγ : 1 < γ) (hb : 0 < b) (hp : 0 < p₁) (hρ : 0 < ρ₁) (hH : 0 < H)
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) :
    (isothermal (idealGas γ) (atmosphereEntropy γ p₁ ρ₁) b p₁ ρ₁ H L₀ L₁).IsEquilibrium :=
  Drain.isEquilibrium_layer h₀ h₁ hH (openAtmosphere_isEquilibrium hγ hb hp hρ h₀ h₁)

end PlasmaEnergy
