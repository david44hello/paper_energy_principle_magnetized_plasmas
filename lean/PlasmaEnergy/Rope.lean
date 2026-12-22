-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.ShortestPaths
public import PlasmaEnergy.RopeLines
public import PlasmaEnergy.Sphere
public import PlasmaEnergy.VerticalCurve

public section

/-!
# Theorem 13: ropes with at most half a turn
-/

open scoped ContDiff Topology
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {R L : ℝ} {Q b : ℝ → ℝ}

namespace Rope

open scoped Gradient

/-! ### The cylinder and the strength of the field -/

theorem axisDist_sq (a : Space) : axisDist a ^ 2 = a 0 ^ 2 + a 1 ^ 2 := Real.sq_sqrt (by positivity)

theorem axisDist_mem (hR : 0 < R) {a : Space} (ha : a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2) : axisDist a ∈ Icc 0 R :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hR.le, ha⟩⟩

theorem mem_carrier (hr : P.IsRope R L Q b) {a : Space} :
    a ∈ P.region.carrier ↔ a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L := by
  rw [hr.region_eq]; rfl

theorem norm_ropeField_sq (Q b : ℝ → ℝ) (a : Space) :
    ‖ropeField Q b a‖ ^ 2 = b (axisDist a) ^ 2 * (1 + axisDist a ^ 2 * Q (axisDist a) ^ 2) := by
  have h1 : ∀ s t : ℝ, ‖(!₂[-(a 1 * (s * t)), a 0 * (s * t), t] : Space)‖ ^ 2
      = t ^ 2 * (1 + (a 0 ^ 2 + a 1 ^ 2) * s ^ 2) := by
    intro s t
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [ropeField, h1, axisDist_sq]

/-- The points of the cylinder strictly inside the wall. -/
theorem isOpen_inside (R L : ℝ) : IsOpen {a : Space | a 0 ^ 2 + a 1 ^ 2 < R ^ 2 ∧ 0 < a 2 ∧ a 2 < L} := by
  have h1 : IsOpen {a : Space | a 0 ^ 2 + a 1 ^ 2 < R ^ 2} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {a : Space | 0 < a 2} := isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {a : Space | a 2 < L} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem mem_nhds_carrier (hr : P.IsRope R L Q b) {a : Space} (ha : a 0 ^ 2 + a 1 ^ 2 < R ^ 2) (h0 : 0 < a 2)
    (hL : a 2 < L) : P.region.carrier ∈ 𝓝 a := by
  refine Filter.mem_of_superset ((isOpen_inside R L).mem_nhds ⟨ha, h0, hL⟩) fun x hx => ?_
  exact (mem_carrier hr).2 ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- A curve in space is differentiable if its three components are. -/
theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hh : HasDerivAt h h' t) : HasDerivAt (fun s => (!₂[f s, g s, h s] : Space)) !₂[f', g', h'] t := by
  have h1 : HasDerivAt (fun s => ![f s, g s, h s]) ![f', g', h'] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_apply {c : ℝ → Space} {c' : Space} {t : ℝ} (h : HasDerivAt c c' t) (i : Fin 3) :
    HasDerivAt (fun s => c s i) (c' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- The rotation by the angle `κ t` around the third axis, together with a rise by `v t`. -/
@[expose] noncomputable def turn (p : Space) (κ v t : ℝ) : Space :=
  !₂[p 0 * Real.cos (κ * t) - p 1 * Real.sin (κ * t), p 0 * Real.sin (κ * t) + p 1 * Real.cos (κ * t), p 2 + v * t]

theorem turn_sq (p : Space) (κ v t : ℝ) : (turn p κ v t) 0 ^ 2 + (turn p κ v t) 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq (κ * t)

theorem turn_two (p : Space) (κ v t : ℝ) : (turn p κ v t) 2 = p 2 + v * t := by
  simp [turn]

theorem turn_zero (p : Space) (κ v : ℝ) : turn p κ v 0 = p := by
  ext i; fin_cases i <;> simp [turn]

theorem axisDist_turn (p : Space) (κ v t : ℝ) : axisDist (turn p κ v t) = axisDist p := by
  rw [axisDist, axisDist, turn_sq]

theorem hasDerivAt_sin_mul (κ : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (κ * t)) κ 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).sin

theorem hasDerivAt_cos_mul (κ : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (κ * t)) 0 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).cos

theorem hasDerivAt_turn (p : Space) (κ v : ℝ) : HasDerivAt (turn p κ v) !₂[-(p 1 * κ), p 0 * κ, v] 0 := by
  have hs := hasDerivAt_sin_mul κ
  have hc := hasDerivAt_cos_mul κ
  have h1 : HasDerivAt (turn p κ v) _ 0 := hasDerivAt_vec ((hc.const_mul (p 0)).sub (hs.const_mul (p 1)))
    ((hs.const_mul (p 0)).add (hc.const_mul (p 1))) (((hasDerivAt_id (0 : ℝ)).const_mul v).const_add (p 2))
  exact h1.congr_deriv (by simp)

/-- The force `(B · ∇) B` of a rope points to the axis and has the strength `r Q² b²`. -/
theorem fderiv_field_field (hP : P.IsBalanced) (hr : P.IsRope R L Q b) {a : Space}
    (ha : a 0 ^ 2 + a 1 ^ 2 < R ^ 2) (h0 : 0 < a 2) (hL : a 2 < L) :
    (fderiv ℝ P.field a (P.field a)) 0 = -(a 0 * (Q (axisDist a) * b (axisDist a)) ^ 2) := by
  have hn := mem_nhds_carrier hr ha h0 hL
  have haD := mem_of_mem_nhds hn
  set κ := Q (axisDist a) * b (axisDist a) with hκ
  set v := b (axisDist a) with hv
  have hF : P.field a = !₂[-(a 1 * κ), a 0 * κ, v] := hr.field_eq a haD
  -- the line through `a`
  set γ : ℝ → Space := turn a κ v with hγ
  have h1 : HasDerivAt γ (P.field a) 0 := hF ▸ hasDerivAt_turn a κ v
  have hγ0 : γ 0 = a := turn_zero a κ v
  have hγd : ∀ t, axisDist (γ t) = axisDist a := axisDist_turn a κ v
  have h3 : HasFDerivAt P.field (fderiv ℝ P.field a) (γ 0) := by
    rw [hγ0]; exact (hP.smooth_field.differentiableAt haD).hasFDerivAt
  have h4 := hasDerivAt_apply (h3.comp_hasDerivAt (0 : ℝ) h1) 0
  have h5 : (fun t => (P.field ∘ γ) t 0) =ᶠ[𝓝 0] fun t =>
      -((a 0 * Real.sin (κ * t) + a 1 * Real.cos (κ * t)) * κ) := by
    have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ P.region.carrier := by
      refine h1.continuousAt.eventually ?_
      rw [hγ0]; exact hn
    filter_upwards [h6] with t ht
    simp only [Function.comp, hr.field_eq _ ht, ropeField, hγd]
    simp [hγ, turn, hκ, hv]
  have h7 : HasDerivAt (fun t : ℝ => -((a 0 * Real.sin (κ * t) + a 1 * Real.cos (κ * t)) * κ))
      (-((a 0 * κ + a 1 * 0) * κ)) 0 := 
    ((((hasDerivAt_sin_mul κ).const_mul (a 0)).add ((hasDerivAt_cos_mul κ).const_mul (a 1))).mul_const κ).neg
  rw [h4.unique (h7.congr_of_eventuallyEq h5)]
  ring

/-- The point at the distance `r` from the axis in the middle of the cylinder. -/
@[expose] noncomputable def ray (L r : ℝ) : Space := !₂[r, 0, L / 2]

theorem axisDist_ray {r : ℝ} (hr : 0 ≤ r) : axisDist (ray L r) = r := by
  simp [axisDist, ray, Real.sqrt_sq hr]

theorem hasDerivAt_ray (r : ℝ) : HasDerivAt (ray L) !₂[1, 0, 0] r :=
  hasDerivAt_vec (hasDerivAt_id r) (hasDerivAt_const r 0) (hasDerivAt_const r (L / 2))

theorem ray_mem (hL : 0 < L) (hr : P.IsRope R L Q b) {r : ℝ} (h : r ∈ Icc 0 R) : ray L r ∈ P.region.carrier := by
  rw [mem_carrier hr]
  have h1 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h.1 h.2 2
  simp only [ray, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by simpa using h1, by linarith, by linarith⟩

/-- The square of the field strength along a radius. -/
theorem norm_field_ray (hL : 0 < L) (hr : P.IsRope R L Q b) {r : ℝ} (h : r ∈ Icc 0 R) :
    ‖P.field (ray L r)‖ ^ 2 = b r ^ 2 * (1 + r ^ 2 * Q r ^ 2) := by
  rw [hr.field_eq _ (ray_mem hL hr h), norm_ropeField_sq, axisDist_ray h.1]

theorem continuousOn_ray (hL : 0 < L) (hP : P.IsBalanced) (hr : P.IsRope R L Q b) :
    ContinuousOn (fun r => ‖P.field (ray L r)‖ ^ 2) (Icc 0 R) :=
  ((hP.smooth_field.continuousOn.comp (fun r _ => (hasDerivAt_ray r).continuousAt.continuousWithinAt)
    fun _ h => ray_mem hL hr h).norm).pow 2

/-- The balance of the magnetic pressure and the magnetic tension: `(n²)' = - 2 r Q² b²`. -/
theorem hasDerivAt_norm_ray (hL : 0 < L) (hP : P.IsBalanced) (hff : P.IsForceFree) (hr : P.IsRope R L Q b) {r : ℝ}
    (h : r ∈ Ioo 0 R) : HasDerivAt (fun s => ‖P.field (ray L s)‖ ^ 2) (-(2 * r * (Q r * b r) ^ 2)) r := by
  have h0 : (ray L r) 0 = r := by simp [ray]
  have h1 : (ray L r) 1 = 0 := by simp [ray]
  have h2 : (ray L r) 2 = L / 2 := by simp [ray]
  have hlt : (ray L r) 0 ^ 2 + (ray L r) 1 ^ 2 < R ^ 2 := by
    rw [h0, h1]; have := pow_lt_pow_left₀ h.2 h.1.le two_ne_zero; simpa using this
  have hn : P.region.carrier ∈ 𝓝 (ray L r) :=
    mem_nhds_carrier hr hlt (by rw [h2]; linarith) (by rw [h2]; linarith)
  have hD := mem_of_mem_nhds hn
  have h3 := fderiv_field_field hP hr hlt (by rw [h2]; linarith) (by rw [h2]; linarith)
  rw [axisDist_ray h.1.le, h0] at h3
  have hpot : ∇ P.potential (ray L r) = 0 := by
    have : P.potential =ᶠ[𝓝 (ray L r)] fun _ => P.potential (ray L r) := by
      filter_upwards [hn] with x hx using hff.2 x hx _ hD
    rw [this.gradient_eq, gradient_fun_const]
  have hbal := hP.force_balance _ hD
  rw [hpot, smul_zero, add_zero, sub_eq_zero] at hbal
  have hn2 : DifferentiableAt ℝ (fun a => ‖P.field a‖ ^ 2) (ray L r) :=
    (hP.smooth_field.differentiableAt hD).norm_sq ℝ
  have hn3 : DifferentiableAt ℝ (fun a => ‖P.field a‖ ^ 2 / 2) (ray L r) := by
    simpa only [div_eq_mul_inv] using hn2.mul_const (2⁻¹ : ℝ)
  have hdf : DifferentiableAt ℝ P.totalPressure (ray L r) := (hP.smooth_pressure.differentiableAt hD).add hn3
  have h4 := hdf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_ray (L := L) r)
  have h5 : fderiv ℝ P.totalPressure (ray L r) !₂[1, 0, 0] = -(r * (Q r * b r) ^ 2) := by
    rw [← inner_gradient_left, hbal, ← h3, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
  rw [h5] at h4
  have h6 : (fun s => ‖P.field (ray L s)‖ ^ 2) =ᶠ[𝓝 r]
      fun s => 2 * ((P.totalPressure ∘ ray L) s - P.pressure (ray L r)) := by
    filter_upwards [(hasDerivAt_ray (L := L) r).continuousAt.eventually hn] with s hs
    simp only [Function.comp, Plasma.totalPressure, hff.1 _ hs _ hD]
    ring
  have h7 := ((h4.sub_const (P.pressure (ray L r))).const_mul 2).congr_of_eventuallyEq h6
  convert h7 using 1
  ring

/-- The function `n² (1 + k² r²)` with `k = Q(r₀)` is smallest at `r₀`. -/
theorem sq_strength_ge (hL : 0 < L) (hP : P.IsBalanced) (hff : P.IsForceFree) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) {r₀ r : ℝ} (hr₀ : r₀ ∈ Icc 0 R) (h : r ∈ Icc 0 R) :
    b r₀ ^ 2 * (1 + r₀ ^ 2 * Q r₀ ^ 2) ^ 2 ≤ b r ^ 2 * (1 + r ^ 2 * Q r ^ 2) * (1 + Q r₀ ^ 2 * r ^ 2) := by
  set f : ℝ → ℝ := fun s => ‖P.field (ray L s)‖ ^ 2 * (1 + Q r₀ ^ 2 * s ^ 2) with hf
  have hfc : ContinuousOn f (Icc 0 R) := (continuousOn_ray hL hP hr).mul (by fun_prop)
  have hfd : ∀ s ∈ Ioo 0 R, HasDerivAt f (2 * s * b s ^ 2 * (Q r₀ ^ 2 - Q s ^ 2)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + Q r₀ ^ 2 * s ^ 2) (Q r₀ ^ 2 * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (Q r₀ ^ 2)).const_add 1
    have h2 := (hasDerivAt_norm_ray hL hP hff hr hs).mul h1
    rw [norm_field_ray hL hr ⟨hs.1.le, hs.2.le⟩] at h2
    convert h2 using 1
    ring
  have hval : ∀ s ∈ Icc 0 R, f s = b s ^ 2 * (1 + s ^ 2 * Q s ^ 2) * (1 + Q r₀ ^ 2 * s ^ 2) := by
    intro s hs; rw [hf]; simp only; rw [norm_field_ray hL hr hs]
  have key : f r₀ ≤ f r := by
    rcases le_total r r₀ with hle | hle
    · have h1 : AntitoneOn f (Icc 0 r₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hfc.mono (Icc_subset_Icc_right hr₀.2)) ?_ ?_
        · rw [interior_Icc]
          exact fun s hs => (hfd s ⟨hs.1, hs.2.trans_le hr₀.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro s hs
          have hs' : s ∈ Ioo 0 R := ⟨hs.1, hs.2.trans_le hr₀.2⟩
          rw [(hfd s hs').deriv]
          have h2 : Q r₀ ^ 2 ≤ Q s ^ 2 := sq_le_sq.2 (hmono ⟨hs.1.le, hs'.2.le⟩ hr₀ hs.2.le)
          exact mul_nonpos_of_nonneg_of_nonpos (by have := hs.1.le; positivity) (by linarith)
      exact h1 ⟨h.1, hle⟩ ⟨hr₀.1, le_rfl⟩ hle
    · have h1 : MonotoneOn f (Icc r₀ R) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hfc.mono (Icc_subset_Icc_left hr₀.1)) ?_ ?_
        · rw [interior_Icc]
          exact fun s hs => (hfd s ⟨hr₀.1.trans_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro s hs
          have hs' : s ∈ Ioo 0 R := ⟨hr₀.1.trans_lt hs.1, hs.2⟩
          rw [(hfd s hs').deriv]
          have h2 : Q s ^ 2 ≤ Q r₀ ^ 2 := sq_le_sq.2 (hmono hr₀ ⟨hs'.1.le, hs'.2.le⟩ hs.1.le)
          exact mul_nonneg (by have := hs'.1.le; positivity) (by linarith)
      exact h1 ⟨le_rfl, hr₀.2⟩ ⟨hle, h.2⟩ hle
  rw [hval _ hr₀, hval _ h] at key
  calc _ = b r₀ ^ 2 * (1 + r₀ ^ 2 * Q r₀ ^ 2) * (1 + Q r₀ ^ 2 * r₀ ^ 2) := by ring
    _ ≤ _ := key

/-! ### The lines of a rope are shortest curves -/

theorem axisDist_helix {r : ℝ} (hr : 0 ≤ r) (θ₀ κ v t : ℝ) : axisDist (helix r θ₀ κ v t) = r := by
  have h1 : (r * Real.cos (θ₀ + κ * t)) ^ 2 + (r * Real.sin (θ₀ + κ * t)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ₀ + κ * t)
  simp only [axisDist, helix, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, Real.sqrt_sq hr]

/-- The length `∫ |B| dl` of a line of the rope at the radius `r` is `b (1 + r² Q²) L`. -/
theorem fieldLength_helix (hr : P.IsRope R L Q b) {c : ℝ → Space} {r θ₀ : ℝ} (h : r ∈ Icc 0 R)
    (hc : P.IsLine c (L / b r)) (hch : ∀ t ∈ Icc 0 (L / b r), c t = helix r θ₀ (Q r * b r) (b r) t) :
    fieldLength P.field c (L / b r) = b r * (1 + r ^ 2 * Q r ^ 2) * L := by
  have hb := hr.pos r h
  have h1 : fieldLength P.field c (L / b r) = ∫ _ in (0 : ℝ)..L / b r, b r ^ 2 * (1 + r ^ 2 * Q r ^ 2) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hc.pos.le fun t ht => ?_
    have ht' := Ioo_subset_Icc_self ht
    have h2 : deriv c t = P.field (c t) :=
      ((hc.hasDerivWithinAt t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    simp only [h2]
    rw [← sq, hr.field_eq _ (hc.mem t ht'), norm_ropeField_sq, hch t ht', axisDist_helix h.1]
  rw [h1, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- The speed of a piecewise smooth curve, multiplied by a continuous function, is integrable. -/
theorem intervalIntegrable_mul_deriv {T : ℝ} (hT : 0 ≤ T) {x : ℝ → Space} (hc : ContinuousOn x (Icc 0 T))
    (hx : PiecewiseSmooth T x) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    IntervalIntegrable (fun t => g t * ‖deriv x t‖) volume 0 T := by
  have h1 : IntervalIntegrable (fun t => ‖deriv x t‖) volume 0 T := by
    obtain ⟨K, hK⟩ := VerticalCurve.exists_lipschitzOnWith hx hc
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    refine IntegrableOn.of_bound (by simp) (stronglyMeasurable_deriv x).norm.aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_norm]
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK
  exact h1.continuousOn_mul (by rwa [uIcc_of_le hT])

end Rope


/-- The strength of the force-free field of a rope: `n² = b² (1 + r² Q²)`. If `|Q|` does not increase, then
`n(r) (1 + k² r²)^(1/2)` with `k = Q(r₀)` is smallest at `r₀`. -/
theorem strength_ge (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced) (hff : P.IsForceFree) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 R) {a : Space}
    (ha : a ∈ P.region.carrier) :
    b r₀ * (1 + r₀ ^ 2 * Q r₀ ^ 2) * (√(1 + Q r₀ ^ 2 * (a 0 ^ 2 + a 1 ^ 2)))⁻¹ ≤ ‖P.field a‖ := by
  have ha' := ((Rope.mem_carrier hr).1 ha).1
  have h1 := Rope.sq_strength_ge hL hP hff hr hmono hr₀ (Rope.axisDist_mem hR ha')
  have h2 : 0 < 1 + Q r₀ ^ 2 * (a 0 ^ 2 + a 1 ^ 2) := by positivity
  rw [← Rope.norm_ropeField_sq, ← hr.field_eq a ha, Rope.axisDist_sq] at h1
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 h2)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt h2.le]
  exact h1

/-- If the twist `|θ(r)| = |L Q(r)|` does not increase with `r` and `|θ(0)| ≤ π`, every line of the rope that runs from
wall to wall is a shortest curve. -/
theorem rope_isShortest (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced) (hff : P.IsForceFree) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) (h0 : |L * Q 0| ≤ Real.pi) {c : ℝ → Space} {T : ℝ}
    (hc : P.IsTiedLine c T) : P.IsShortest c T := by
  obtain ⟨r₀, hr₀, θ₀, rfl, hch⟩ := eq_helix_of_isTiedLine hR hL hP.isFlux hr hc
  have hb := hr.pos r₀ hr₀
  have hT : 0 < L / b r₀ := hc.1.pos
  set T := L / b r₀ with hTdef
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rintro x hx ⟨H, hHc, hHD, hH, hHe⟩
  have hxc : ContinuousOn x (Icc 0 T) := by
    have h1 : ContinuousOn (fun t : ℝ => H 1 t) (Icc 0 T) :=
      hHc.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨h01, ht⟩
    exact h1.congr fun t ht => (hH t ht).2.symm
  have hxD : ∀ t ∈ Icc 0 T, x t ∈ P.region.carrier := fun t ht => (hH t ht).2 ▸ hHD 1 h01 t ht
  have hx0 : x 0 = !₂[r₀ * Real.cos θ₀, r₀ * Real.sin θ₀, 0] := by
    rw [← (hH 0 h0T).2, (hHe 1 h01).1, hch 0 h0T]; simp [helix]
  have hxT : x T = !₂[r₀ * Real.cos (θ₀ + Q r₀ * L), r₀ * Real.sin (θ₀ + Q r₀ * L), L] := by
    have h1 : Q r₀ * b r₀ * T = Q r₀ * L := by rw [hTdef]; field_simp
    have h2 : b r₀ * T = L := by rw [hTdef]; field_simp
    rw [← (hH T hTT).2, (hHe 1 h01).2, hch T hTT, helix, h1, h2]
  have hk : |Q r₀| * L ≤ Real.pi := by
    have h1 : |Q r₀| ≤ |Q 0| := hmono ⟨le_rfl, hR.le⟩ hr₀ hr₀.1
    rw [abs_mul, abs_of_pos hL] at h0
    calc |Q r₀| * L ≤ |Q 0| * L := mul_le_mul_of_nonneg_right h1 hL.le
      _ = L * |Q 0| := mul_comm _ _
      _ ≤ _ := h0
  have hlen := helix_le_length hL.le hk hT hxc hx hx0 hxT
  have hg : ContinuousOn (fun t => (√(1 + Q r₀ ^ 2 * (x t 0 ^ 2 + x t 1 ^ 2)))⁻¹) (Icc 0 T) := by
    have h1 : ∀ i : Fin 3, ContinuousOn (fun t => x t i) (Icc 0 T) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hxc
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) fun t _ => (Real.sqrt_pos.2 (by positivity)).ne'
    exact continuousOn_const.add (continuousOn_const.mul (((h1 0).pow 2).add ((h1 1).pow 2)))
  have hF : ContinuousOn (fun t => ‖P.field (x t)‖) (Icc 0 T) :=
    (hP.smooth_field.continuousOn.comp hxc hxD).norm
  have hN : 0 ≤ b r₀ * (1 + r₀ ^ 2 * Q r₀ ^ 2) := by positivity
  rw [Rope.fieldLength_helix hr hr₀ hc.1 hch]
  refine (mul_le_mul_of_nonneg_left hlen hN).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT.le ((Rope.intervalIntegrable_mul_deriv hT.le hxc hx hg).const_mul _)
    (Rope.intervalIntegrable_mul_deriv hT.le hxc hx hF) fun t ht => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (strength_ge hR hL hP hff hr hmono hr₀ (hxD t ht)) (norm_nonneg _)

/-- Every point of the cylinder lies on a line of the rope that runs from wall to wall. -/
theorem Rope.ae_exists_line (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced) (hr : P.IsRope R L Q b) :
    ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T := by
  filter_upwards [ae_restrict_mem hP.region_regular.measurableSet_carrier] with a ha
  obtain ⟨r, hrR, θ₀, h⟩ := exists_helix hR hL hr ha
  exact ⟨_, _, isTiedLine_helix hR hL hr hrR θ₀, h⟩

/-- **Theorem 13** (a), first part, for a rope whose forces balance with uniform pressure and without gravity. If the twist
`|θ(r)| = |L Q(r)|` does not increase with `r` and `|θ(0)| ≤ π`, the field has the least energy among all fields with the
same connections. -/
theorem rope_isLeastField (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced) (hff : P.IsForceFree) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) (h0 : |L * Q 0| ≤ Real.pi) : P.IsLeastField :=
  isLeastField_of_isShortest hP (by rw [hr.region_eq]; rfl) (by rw [hr.region_eq]; exact isBounded_cylinder R L)
    (by rw [hr.region_eq]; exact hasPiecewiseSmoothWall_cylinder hR hL) (Rope.ae_exists_line hR hL hP hr)
    fun _ _ hc => rope_isShortest hR hL hP hff hr hmono h0 hc

/-- **Theorem 13** (a), second part. Let a rope be in equilibrium in a gas of uniform pressure and without gravity. If its twist
`|θ(r)| = |L Q(r)|` does not increase with `r` and `|θ(0)| ≤ π`, no ideal motion of any size can release energy. -/
theorem rope_isMinimum (hR : 0 < R) (hL : 0 < L) (hP : P.IsEquilibrium) (hff : P.IsForceFree) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) (h0 : |L * Q 0| ≤ Real.pi) : P.IsMinimum :=
  isMinimum_of_isShortest hP (by rw [hr.region_eq]; exact isBounded_cylinder R L) hff
    (Rope.ae_exists_line hR hL hP.toIsBalanced hr)
    fun _ _ hc => rope_isShortest hR hL hP.toIsBalanced hff hr hmono h0 hc

namespace Rope

/-! ### A field with less twist and the same connections -/

/-- The field with the axial component of Gold and Hoyle for the twist `q` and with the twist `q'`. -/
theorem ropeField_apply (Bc q q' : ℝ) (a : Space) : ropeField (fun _ => q') (goldHoyle Bc q) a =
    !₂[-(a 1 * (q' * (Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))))), a 0 * (q' * (Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2)))),
      Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))] := by
  simp only [ropeField, goldHoyle, axisDist_sq]

theorem contDiff_ropeField (Bc q q' : ℝ) : ContDiff ℝ ∞ (ropeField (fun _ => q') (goldHoyle Bc q)) := by
  have h1 : ∀ i : Fin 3, ContDiff ℝ ∞ fun a : Space => a i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun a : Space => Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2)) :=
    contDiff_const.div (contDiff_const.add (contDiff_const.mul (((h1 0).pow 2).add ((h1 1).pow 2))))
      fun a => by positivity
  rw [funext (ropeField_apply Bc q q'), contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((h1 1).mul (contDiff_const.mul h2)).neg
  · exact (h1 0).mul (contDiff_const.mul h2)
  · exact h2

/-- The derivative along a coordinate axis. -/
theorem fderiv_single {B : Space → Space} {a : Space} (hB : DifferentiableAt ℝ B a) (i : Fin 3) {d : ℝ}
    (h : HasDerivAt (fun s : ℝ => B (a + s • EuclideanSpace.single i 1) i) d 0) :
    fderiv ℝ B a (EuclideanSpace.single i 1) i = d := by
  have h1 : HasDerivAt (fun s : ℝ => a + s • (EuclideanSpace.single i 1 : Space)) (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1 : Space)).const_add a
  have h2 : HasFDerivAt B (fderiv ℝ B a) (a + (0 : ℝ) • (EuclideanSpace.single i 1 : Space)) := by
    simpa using hB.hasFDerivAt
  exact (hasDerivAt_apply (h2.comp_hasDerivAt (0 : ℝ) h1) i).unique h

theorem trace_ropeField (Bc q q' : ℝ) (a : Space) :
    LinearMap.trace ℝ Space (fderiv ℝ (ropeField (fun _ => q') (goldHoyle Bc q)) a) = 0 := by
  have hd := ((contDiff_ropeField Bc q q').differentiable (by simp)) a
  have hs : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => Bc / (1 + q ^ 2 * ((u + s) ^ 2 + v ^ 2)))
      (-(Bc * (q ^ 2 * (2 * u))) / (1 + q ^ 2 * (u ^ 2 + v ^ 2)) ^ 2) 0 := by
    intro u v
    have h1 : HasDerivAt (fun s : ℝ => (u + s) ^ 2) (2 * u) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add u).fun_pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ => 1 + q ^ 2 * ((u + s) ^ 2 + v ^ 2)) (q ^ 2 * (2 * u)) 0 :=
      ((h1.add_const (v ^ 2)).const_mul (q ^ 2)).const_add 1
    exact ((hasDerivAt_const (0 : ℝ) Bc).fun_div h2 (by positivity)).congr_deriv (by simp)
  have h0 := fderiv_single hd 0 ((((hs (a 0) (a 1)).const_mul q').const_mul (a 1)).fun_neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [ropeField_apply]))
  have h1 := fderiv_single hd 1 ((((hs (a 1) (a 0)).const_mul q').const_mul (a 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [ropeField_apply, add_comm]))
  have h2 := fderiv_single hd 2 (d := 0) (by
    refine (hasDerivAt_const (0 : ℝ) (Bc / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2)))).congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall fun s => ?_
    simp [ropeField_apply])
  rw [FieldFlow.trace_eq, Fin.sum_univ_three, h0, h1, h2, add_comm (a 1 ^ 2)]
  ring

/-- At a smooth point of the wall the direction around the axis is tangent to the wall. -/
theorem fderiv_wall_eq_zero (hr : P.IsRope R L Q b) {p : Space} (hp : p ∈ P.region.carrier) {g : Space → ℝ}
    (hg : IsWallFunction P.region.carrier p g) : fderiv ℝ g p !₂[-p 1, p 0, 0] = 0 := by
  obtain ⟨hg1, hg0, -, hgD⟩ := hg
  have h1 : HasDerivAt (turn p 1 0) !₂[-p 1, p 0, 0] 0 := by simpa using hasDerivAt_turn p 1 0
  have h2 : HasFDerivAt g (fderiv ℝ g p) (turn p 1 0 0) := by
    rw [turn_zero]; exact (hg1.differentiableAt one_ne_zero).hasFDerivAt
  have h3 : IsLocalMax (g ∘ turn p 1 0) 0 := by
    have h4 : Filter.Tendsto (turn p 1 0) (𝓝 0) (𝓝 p) := by
      have := h1.continuousAt.tendsto; rwa [turn_zero] at this
    filter_upwards [h4.eventually hgD] with t ht
    simp only [Function.comp, turn_zero, hg0]
    refine ht.1 ((mem_carrier hr).2 ?_)
    rw [turn_sq, turn_two, zero_mul, add_zero]
    exact (mem_carrier hr).1 hp
  exact h3.hasDerivAt_eq_zero (h2.comp_hasDerivAt (0 : ℝ) h1)

/-- A field line on `[0, T]` after a change of its parameter to `[0, 1]`. -/
theorem line_unit {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    ContinuousOn (fun r => c (r * T)) (Icc 0 1) ∧ ∀ r ∈ Icc (0 : ℝ) 1, c (r * T) ∈ P.region.carrier := by
  have h1 : MapsTo (fun r : ℝ => r * T) (Icc 0 1) (Icc 0 T) := fun r hr =>
    ⟨mul_nonneg hr.1 hc.pos.le, by nlinarith [hr.2, hc.pos]⟩
  exact ⟨(TheoremTwo.continuousOn_line hc).comp (by fun_prop) h1, fun r hr => hc.mem _ (h1 hr)⟩

/-- If the twists `q L` and `q' L` differ by a multiple of a full turn, the two fields with the same axial component
have the same connections. -/
theorem hasSameConnections {Bc q q' : ℝ} (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {n : ℤ} (hq : q' * L = q * L + n * (2 * Real.pi)) :
    P.HasSameConnections (ropeField (fun _ => q') (goldHoyle Bc q)) := by
  have hr' : ({P with field := ropeField (fun _ => q') (goldHoyle Bc q)} : Plasma).IsRope R L (fun _ => q')
      (goldHoyle Bc q) := ⟨hr.region_eq, fun _ _ => rfl, hr.pos⟩
  refine ⟨(contDiff_ropeField Bc q q').smoothUpTo _, fun a _ => trace_ropeField Bc q q' a, ?_, ?_⟩
  · intro p hp g hg
    have hpD := hP.region_regular.isClosed.frontier_subset hp
    have h1 : ropeField (fun _ => q') (goldHoyle Bc q) p =
        P.field p + ((q' - q) * goldHoyle Bc q (axisDist p)) • !₂[-p 1, p 0, 0] := by
      rw [hr.field_eq p hpD]
      ext i
      fin_cases i <;> simp [ropeField] <;> ring
    rw [h1, map_add, map_smul, fderiv_wall_eq_zero hr hpD hg, smul_zero, add_zero]
  · refine Filter.Eventually.of_forall fun a c T hc _ => ?_
    obtain ⟨r, hrR, θ₀, rfl, hch⟩ := eq_helix_of_isTiedLine hR hL hP.isFlux hr hc
    have hc' := isTiedLine_helix hR hL hr' hrR θ₀
    refine ⟨_, _, hc', ?_⟩
    have hb := hr.pos r hrR
    have hT := hc.1.pos
    have hD : Convex ℝ P.region.carrier := by rw [hr.region_eq]; exact convex_cylinder R L
    refine canDeform_of_convex hD zero_le_one (line_unit hc.1).1 (line_unit hc'.1).1 (line_unit hc.1).2
      (line_unit hc'.1).2 ?_ ?_
    · simp only [zero_mul]
      rw [hch 0 ⟨le_rfl, hT.le⟩]
      simp [helix]
    · simp only [one_mul]
      rw [hch _ ⟨hT.le, le_rfl⟩, helix, helix]
      have h1 : ∀ s : ℝ, s * goldHoyle Bc q r * (L / goldHoyle Bc q r) = s * L := by
        intro s; field_simp
      rw [h1, h1, hq, ← add_assoc, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- With less twist and the same axial component the energy is smaller. -/
theorem energy_lt {Bc q q' : ℝ} (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc) (hP : P.IsBalanced)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) (hq : q' ^ 2 < q ^ 2) :
    ∫ a in P.region.carrier, ‖ropeField (fun _ => q') (goldHoyle Bc q) a‖ ^ 2 <
      ∫ a in P.region.carrier, ‖P.field a‖ ^ 2 := by
  have hK : IsCompact P.region.carrier := by
    refine Metric.isCompact_of_isClosed_isBounded hP.region_regular.isClosed ?_
    rw [hr.region_eq]; exact isBounded_cylinder R L
  have h1 : IntegrableOn (fun a => ‖P.field a‖ ^ 2) P.region.carrier :=
    (hP.smooth_field.continuousOn.norm.pow 2).integrableOn_compact hK
  have h2 : IntegrableOn (fun a => ‖ropeField (fun _ => q') (goldHoyle Bc q) a‖ ^ 2) P.region.carrier :=
    ((contDiff_ropeField Bc q q').continuous.norm.pow 2).continuousOn.integrableOn_compact hK
  have hdiff : ∀ a ∈ P.region.carrier, ‖P.field a‖ ^ 2 - ‖ropeField (fun _ => q') (goldHoyle Bc q) a‖ ^ 2 =
      goldHoyle Bc q (axisDist a) ^ 2 * (a 0 ^ 2 + a 1 ^ 2) * (q ^ 2 - q' ^ 2) := by
    intro a ha
    rw [hr.field_eq a ha, norm_ropeField_sq, norm_ropeField_sq, axisDist_sq]
    ring
  have hgpos : ∀ s : ℝ, 0 < goldHoyle Bc q s := fun s => div_pos hB (by positivity)
  rw [← sub_pos, ← integral_sub h1 h2]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun a => ‖P.field a‖ ^ 2 -
    ‖ropeField (fun _ => q') (goldHoyle Bc q) a‖ ^ 2) ?_ (h1.sub h2)).2 ?_
  · filter_upwards [ae_restrict_mem hP.region_regular.measurableSet_carrier] with a ha
    simp only [Pi.zero_apply]
    rw [hdiff a ha]
    have h5 : 0 ≤ q ^ 2 - q' ^ 2 := (sub_pos.2 hq).le
    positivity
  · set U : Set Space := {a | 0 < a 0} ∩ {a | a 0 ^ 2 + a 1 ^ 2 < R ^ 2 ∧ 0 < a 2 ∧ a 2 < L} with hU
    have hUo : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_inside R L)
    have hne : U.Nonempty := by
      refine ⟨ray L (R / 2), ?_, ?_, ?_, ?_⟩
      · simp [ray, hR]
      · simp only [ray, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
      · simp [ray, hL]
      · simp [ray, hL]
    refine (hUo.measure_pos volume hne).trans_le (measure_mono ?_)
    rintro a ⟨ha0, ha, hz0, hzL⟩
    have haD : a ∈ P.region.carrier := (mem_carrier hr).2 ⟨ha.le, hz0.le, hzL.le⟩
    refine ⟨?_, haD⟩
    rw [Function.mem_support, hdiff a haD]
    have h3 : 0 < a 0 := ha0
    have h4 := hgpos (axisDist a)
    have h5 : 0 < q ^ 2 - q' ^ 2 := sub_pos.2 hq
    positivity

/-- If the twist is more than half a turn, there is a smaller twist that differs from it by a full turn. -/
theorem exists_smaller_twist {q : ℝ} (hL : 0 < L) (h : Real.pi < |q * L|) :
    ∃ (q' : ℝ) (n : ℤ), q' * L = q * L + n * (2 * Real.pi) ∧ q' ^ 2 < q ^ 2 := by
  have hpi := Real.pi_pos
  have key : ∀ n : ℤ, (q * L + n * (2 * Real.pi)) ^ 2 < (q * L) ^ 2 →
      ∃ (q' : ℝ) (n : ℤ), q' * L = q * L + n * (2 * Real.pi) ∧ q' ^ 2 < q ^ 2 := by
    intro n hn
    have h1 : (q * L + n * (2 * Real.pi)) / L * L = q * L + n * (2 * Real.pi) := div_mul_cancel₀ _ hL.ne'
    refine ⟨(q * L + n * (2 * Real.pi)) / L, n, h1, ?_⟩
    rw [← h1, mul_pow, mul_pow] at hn
    exact lt_of_mul_lt_mul_right hn (by positivity)
  rcases lt_abs.1 h with h1 | h1
  · refine key (-1) ?_
    push_cast
    nlinarith
  · refine key 1 ?_
    push_cast
    nlinarith

end Rope

/-- **Theorem 13** (b). The field of Gold and Hoyle has the least energy among all fields with the same connections if
and only if its twist `θ = q L` is at most half a turn, `|θ| ≤ π`. -/
theorem goldHoyle_isLeastField_iff {Bc q : ℝ} (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc) (hP : P.IsBalanced)
    (hff : P.IsForceFree) (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) : P.IsLeastField ↔ |q * L| ≤ Real.pi := by
  constructor
  · intro h
    by_contra hq
    obtain ⟨q', n, h1, h2⟩ := Rope.exists_smaller_twist hL (not_le.1 hq)
    exact (Rope.energy_lt hR hL hB hP hr h2).not_ge (h _ (Rope.hasSameConnections hR hL hP hr h1))
  · intro h
    exact rope_isLeastField hR hL hP hff hr (fun _ _ _ _ _ => le_rfl) (by rwa [mul_comm L q])

end PlasmaEnergy
