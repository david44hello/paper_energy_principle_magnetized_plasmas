-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Curl
public import PlasmaEnergy.RopeTwist

public section

/-!
# A vector potential of the field of Gold and Hoyle
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

/-- The vector potential `λ(s) (-y, x, -q s)` of the field of Gold and Hoyle, where `s = r²` and
`λ(s) = (B_c/2) ∫_0^1 dσ/(1 + q² s σ) = B_c log (1 + q² s)/(2 q² s)`. -/
@[expose] noncomputable def ropePotential (Bc q : ℝ) (a : Space) : Space :=
  (Bc / 2 * ∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2) * σ)⁻¹) • !₂[-a 1, a 0, -(q * (a 0 ^ 2 + a 1 ^ 2))]

/-- The substitution `σ = t²` replaces the affine denominator by a denominator
that is positive for every real `t`. -/
private lemma integral_inv_affine_eq_square (c : ℝ) (hc : 0 ≤ c) :
    (∫ σ in (0 : ℝ)..1, (1 + c * σ)⁻¹) =
      ∫ t in (0 : ℝ)..1, 2 * t * (1 + c * t ^ 2)⁻¹ := by
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ => t ^ 2)
      (f' := fun t : ℝ => 2 * t)
      (g := fun σ : ℝ => (1 + c * σ)⁻¹)
      (by fun_prop)
      (by
        intro t ht
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1 <;>
          simp [pow_two, two_mul] <;> rfl)
      (by
        intro t ht
        have ht0 : 0 < t := by simpa using ht.1
        positivity)
  convert hsub.symm using 1 <;>
    norm_num [Function.comp_def, mul_comm]

theorem contDiff_ropePotential (Bc q : ℝ) : ContDiff ℝ ∞ (ropePotential Bc q) := by
  let I : Space → ℝ := fun a =>
    ∫ t in (0 : ℝ)..1,
      2 * t * (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2) * t ^ 2)⁻¹
  have hkernel :
      ContDiff ℝ ∞ (fun p : Space × ℝ =>
        2 * p.2 *
          (1 + q ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2) * p.2 ^ 2)⁻¹) := by
    have hnum : ContDiff ℝ ∞ (fun p : Space × ℝ => 2 * p.2) := by
      fun_prop
    have hden :
        ContDiff ℝ ∞ (fun p : Space × ℝ =>
          1 + q ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2) * p.2 ^ 2) := by
      fun_prop
    have hne :
        ∀ p : Space × ℝ,
          1 + q ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2) * p.2 ^ 2 ≠ 0 := by
      intro p
      exact ne_of_gt (by positivity)
    exact hnum.mul (hden.inv hne)
  have hI : ContDiff ℝ ∞ I := by
    exact ParameterIntegral.contDiff_integral hkernel 0 1
  have hvector :
      ContDiff ℝ ∞ (fun a : Space =>
        !₂[-a 1, a 0, -(q * (a 0 ^ 2 + a 1 ^ 2))]) := by
    apply contDiff_euclidean.2
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun a : Space => -a 1)
      fun_prop
    · change ContDiff ℝ ∞ (fun a : Space => a 0)
      fun_prop
    · change ContDiff ℝ ∞ (fun a : Space => -(q * (a 0 ^ 2 + a 1 ^ 2)))
      fun_prop
  have heq : ropePotential Bc q =
      (fun a : Space =>
        (Bc / 2 * I a) •
          !₂[-a 1, a 0, -(q * (a 0 ^ 2 + a 1 ^ 2))]) := by
    funext a
    dsimp only [ropePotential, I]
    rw [integral_inv_affine_eq_square
      (q ^ 2 * (a 0 ^ 2 + a 1 ^ 2)) (by positivity)]
  rw [heq]
  exact (contDiff_const.mul hI).smul hvector

/-- The integral `ℓ(s)`, `s = |W|²`, of the vector potential satisfies `ℓ + s ℓ' = 1/(1 + q² s)`. -/
private theorem exists_deriv_integral (q : ℝ) (W : ℂ) : ∃ N : ℝ,
    (∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * RopeTwist.dot W W * σ)⁻¹) + RopeTwist.dot W W * N
        = (1 + q ^ 2 * RopeTwist.dot W W)⁻¹ ∧
    ∀ v : ℂ, HasDerivAt (fun t : ℝ => ∫ σ in (0 : ℝ)..1,
        (1 + q ^ 2 * RopeTwist.dot (W + t • v) (W + t • v) * σ)⁻¹) (2 * RopeTwist.dot W v * N) 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · refine ⟨0, by simp, fun v => ?_⟩
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · obtain ⟨N₀, h1, h2⟩ := RopeTwist.exists_deriv_coef 1 q W
    have hW := RopeTwist.dot_self_nonneg W
    have hpos : 1 + q ^ 2 * RopeTwist.dot W W ≠ 0 := by positivity
    have hint : ∀ U : ℂ, ∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * RopeTwist.dot U U * σ)⁻¹
        = (1 + q ^ 2 * RopeTwist.dot U U)⁻¹ - RopeTwist.coef 1 q U / q := by
      intro U
      rw [RopeTwist.coef_eq]
      field_simp
      ring
    refine ⟨-(q ^ 2 / (1 + q ^ 2 * RopeTwist.dot W W) ^ 2) - N₀ / q, ?_, fun v => ?_⟩
    · have h3 : RopeTwist.coef 1 q W = RopeTwist.dens 1 q (RopeTwist.dot W W) / 2 - RopeTwist.dot W W * N₀ := by
        linarith
      rw [hint, h3, RopeTwist.dens]
      field_simp
      ring
    · simp only [hint]
      have h3 : HasDerivAt (fun t : ℝ => RopeTwist.dot (W + t • v) (W + t • v)) (2 * RopeTwist.dot W v) 0 := by
        have hre : HasDerivAt (fun t : ℝ => (W + t • v).re) v.re 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add W.re
        have him : HasDerivAt (fun t : ℝ => (W + t • v).im) v.im 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add W.im
        refine ((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_deriv ?_
        rw [zero_smul, add_zero, RopeTwist.dot]
        ring
      have h4 := ((h3.const_mul (q ^ 2)).const_add 1).fun_inv (by rw [zero_smul, add_zero]; exact hpos)
      refine (h4.fun_sub ((h2 v).div_const q)).congr_deriv ?_
      rw [zero_smul, add_zero]
      ring

/-- The derivative of a component along a line. -/
private theorem fderiv_apply_of_line {F : Space → Space} {a v : Space} (hF : DifferentiableAt ℝ F a) (i : Fin 3)
    {d : ℝ} (h : HasDerivAt (fun t : ℝ => F (a + t • v) i) d 0) : fderiv ℝ F a v i = d := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp a hF.hasFDerivAt
  have h2 : fderiv ℝ (fun x => F x i) a v = fderiv ℝ F a v i :=
    congrArg (fun M : Space →L[ℝ] ℝ => M v) h1.fderiv
  rw [← h2]
  exact RopeTwist.fderiv_line h1.differentiableAt h

theorem curl_ropePotential (Bc q : ℝ) (a : Space) :
    curl (ropePotential Bc q) a = ropeField (fun _ => q) (goldHoyle Bc q) a := by
  let W : Space → ℂ := fun x => ⟨x 0, x 1⟩
  have hdot : ∀ x : Space, RopeTwist.dot (W x) (W x) = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    simp only [RopeTwist.dot, W]; ring
  obtain ⟨N, hN, hd⟩ := exists_deriv_integral q (W a)
  rw [hdot] at hN
  set I := ∫ σ in (0 : ℝ)..1, (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2) * σ)⁻¹ with hI
  -- the derivative of the integral in the direction `v`
  have hint : ∀ v : Space, HasDerivAt (fun t : ℝ => ∫ σ in (0 : ℝ)..1,
      (1 + q ^ 2 * ((a + t • v) 0 ^ 2 + (a + t • v) 1 ^ 2) * σ)⁻¹) (2 * (a 0 * v 0 + a 1 * v 1) * N) 0 := by
    intro v
    refine (hd (W v)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have h1 : W a + t • W v = W (a + t • v) := by
      apply Complex.ext <;> simp [W]
    simp only [h1, hdot]
  have hc : ∀ (v : Space) (i : Fin 3), HasDerivAt (fun t : ℝ => (a + t • v) i) (v i) 0 := fun v i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (a i)
  have hF : DifferentiableAt ℝ (ropePotential Bc q) a := (contDiff_ropePotential Bc q).differentiable (by simp) a

  have h0 : ∀ v : Space, fderiv ℝ (ropePotential Bc q) a v 0
      = Bc / 2 * (2 * (a 0 * v 0 + a 1 * v 1) * N) * -a 1 + Bc / 2 * I * -v 1 := by
    intro v
    refine fderiv_apply_of_line hF 0 ((((hint v).const_mul (Bc / 2)).fun_mul (hc v 1).fun_neg).congr_deriv ?_)
    rw [zero_smul, add_zero]
  have h1 : ∀ v : Space, fderiv ℝ (ropePotential Bc q) a v 1
      = Bc / 2 * (2 * (a 0 * v 0 + a 1 * v 1) * N) * a 0 + Bc / 2 * I * v 0 := by
    intro v
    refine fderiv_apply_of_line hF 1 ((((hint v).const_mul (Bc / 2)).fun_mul (hc v 0)).congr_deriv ?_)
    rw [zero_smul, add_zero]
  have h2 : ∀ v : Space, fderiv ℝ (ropePotential Bc q) a v 2
      = Bc / 2 * (2 * (a 0 * v 0 + a 1 * v 1) * N) * -(q * (a 0 ^ 2 + a 1 ^ 2))
        + Bc / 2 * I * -(q * (2 * a 0 * v 0 + 2 * a 1 * v 1)) := by
    intro v
    have h3 : HasDerivAt (fun t : ℝ => -(q * ((a + t • v) 0 ^ 2 + (a + t • v) 1 ^ 2)))
        (-(q * (2 * a 0 * v 0 + 2 * a 1 * v 1))) 0 :=
      (((((hc v 0).fun_pow 2).fun_add ((hc v 1).fun_pow 2)).const_mul q).fun_neg).congr_deriv (by simp)
    refine fderiv_apply_of_line hF 2 ((((hint v).const_mul (Bc / 2)).fun_mul h3).congr_deriv ?_)
    rw [zero_smul, add_zero]
  have hfield : ropeField (fun _ => q) (goldHoyle Bc q) a
      = !₂[-(a 1 * (q * (Bc * (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))⁻¹))), a 0 * (q * (Bc * (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))⁻¹)),
        Bc * (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))⁻¹] := by
    have h3 : axisDist a ^ 2 = a 0 ^ 2 + a 1 ^ 2 := Real.sq_sqrt (by positivity)
    simp only [ropeField, goldHoyle, h3, div_eq_mul_inv]
  rw [hfield, ← hN]
  ext i
  fin_cases i
  · change fderiv ℝ (ropePotential Bc q) a (EuclideanSpace.single 1 1) 2
      - fderiv ℝ (ropePotential Bc q) a (EuclideanSpace.single 2 1) 1 = -(a 1 * (q * (Bc * (I + (a 0 ^ 2 + a 1 ^ 2) * N))))
    rw [h2, h1]
    simp
    ring
  · change fderiv ℝ (ropePotential Bc q) a (EuclideanSpace.single 2 1) 0
      - fderiv ℝ (ropePotential Bc q) a (EuclideanSpace.single 0 1) 2 = a 0 * (q * (Bc * (I + (a 0 ^ 2 + a 1 ^ 2) * N)))
    rw [h0, h2]
    simp
    ring
  · change fderiv ℝ (ropePotential Bc q) a (EuclideanSpace.single 0 1) 1
      - fderiv ℝ (ropePotential Bc q) a (EuclideanSpace.single 1 1) 0 = Bc * (I + (a 0 ^ 2 + a 1 ^ 2) * N)
    rw [h1, h0]
    simp
    ring

end PlasmaEnergy
