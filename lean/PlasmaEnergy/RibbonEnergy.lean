-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Thickness
public import PlasmaEnergy.RibbonIntegral
public import PlasmaEnergy.RibbonInner
public import PlasmaEnergy.RibbonOuter

public section

/-!
# A thin ribbon that follows a curve of negative energy lowers the energy of the plasma
-/

open scoped ContDiff
open MeasureTheory Set Filter

namespace PlasmaEnergy

variable {P : Plasma} {vert : Bool} {L₀ L₁ H : ℝ}

/-! ## Small tools -/

private theorem eventually_small (A : ℝ) {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), A * d ^ n < B := by
  have h : Tendsto (fun d : ℝ => A * d ^ n) (nhds 0) (nhds (A * 0 ^ n)) := by
    exact (continuous_const.mul (continuous_pow n)).tendsto 0
  rw [zero_pow hn, mul_zero] at h
  exact (h.eventually (gt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds

/-- The integral of a function that is continuous in the parameter and in the variable over a compact set is
continuous in the parameter. -/
theorem continuousOn_integral {E : Type} [NormedAddCommGroup E] {S : Set E} (hS : IsCompact S) {a b : ℝ}
    {f : E → ℝ → ℝ} (hf : ContinuousOn (fun p : E × ℝ => f p.1 p.2) (S ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ l in Icc a b, f x l) S := by
  obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hf
  intro x hx
  refine continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hf.comp (by fun_prop : ContinuousOn (fun l : ℝ => (z, l)) (Icc a b)) fun l hl =>
      ⟨hz, hl⟩).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl using hC (z, l) ⟨hz, hl⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    exact ContinuousWithinAt.comp (f := fun z : E => (z, l)) (g := fun p : E × ℝ => f p.1 p.2)
      (t := S ×ˢ Icc a b) (hf (x, l) ⟨hx, hl⟩) (by fun_prop) fun z hz => ⟨hz, hl⟩

private theorem integral_le_const {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ l ∈ Icc a b, f l ≤ c) : ∫ l in Icc a b, f l ≤ c * (b - a) := by
  have h1 := setIntegral_mono_on (hf.integrableOn_compact isCompact_Icc)
    (show IntegrableOn (fun _ : ℝ => c) (Icc a b) from continuous_const.integrableOn_Icc) measurableSet_Icc h
  refine h1.trans (le_of_eq ?_)
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]

private theorem integral_le_shift {a b e : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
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

/-- The displacement outside the ribbon is bounded on the whole plane by the thickness. -/
theorem abs_outerShift_le {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J h κ χ : ℝ → ℝ} {y₁ y₂ C m : ℝ} (hΨ : IsSheetFamily Ψ J)
    (hκ : IsCutoff κ χ y₁ y₂) (hC : 0 ≤ C)
    (hf : ∀ c ∈ Icc (0 : ℝ) 1, ∀ u, 1 + c * (J u.2 - 1) ≤ C * (fderiv ℝ (Ψ c) u).det) (hh0 : ∀ q, 0 < h q)
    (hm : ∀ q, h q ≤ m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u : ℝ × ℝ) : |outerShift Ψ J h κ τ u| ≤ (C + 1) * m := by
  have h1 : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖sheetSpacing Ψ J h (τ * κ t) u - h u.1‖ ≤ (C + 1) * m := by
    intro t _
    have hc : τ * κ t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hτ.1 (hκ.core_mem t).1,
      mul_le_one₀ hτ.2 (hκ.core_mem t).1 (hκ.core_mem t).2⟩
    have h2 := sheetSpacing_pos (h := h) hΨ hh0 hc u
    have h3 : sheetSpacing Ψ J h (τ * κ t) u ≤ C * m := by
      have hd := hΨ.det_pos _ hc (Function.invFun (Ψ (τ * κ t)) u)
      rw [sheetSpacing]
      rw [div_le_iff₀ hd]
      have h4 := hf _ hc (Function.invFun (Ψ (τ * κ t)) u)
      have h5 := hh0 (Function.invFun (Ψ (τ * κ t)) u).1
      have h6 := hm (Function.invFun (Ψ (τ * κ t)) u).1
      calc _ ≤ h (Function.invFun (Ψ (τ * κ t)) u).1 *
            (C * (fderiv ℝ (Ψ (τ * κ t)) (Function.invFun (Ψ (τ * κ t)) u)).det) :=
            mul_le_mul_of_nonneg_left h4 h5.le
        _ ≤ m * (C * (fderiv ℝ (Ψ (τ * κ t)) (Function.invFun (Ψ (τ * κ t)) u)).det) :=
            mul_le_mul_of_nonneg_right h6 (mul_nonneg hC hd.le)
        _ = _ := by ring
    have h7 := hh0 u.1
    have h8 := hm u.1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith
    · linarith
  have h9 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  simpa [outerShift, sheetShift] using h9

private theorem continuousOn_planeW_line {q₀ y₀ q Λ : ℝ} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J : ℝ → ℝ}
    (cW : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => planeW P vert y₀ Ψ J z.1 z.2) (Icc 0 1 ×ˢ planeBox vert L₀ H q₀))
    (hq : ∀ l ∈ Icc 0 Λ, (q, l) ∈ planeBox vert L₀ H q₀) :
    ContinuousOn (fun l => planeW P vert y₀ Ψ J 1 (q, l)) (Icc 0 Λ) :=
  ContinuousOn.comp (g := fun z : ℝ × (ℝ × ℝ) => planeW P vert y₀ Ψ J z.1 z.2) (f := fun l : ℝ => ((1 : ℝ), (q, l)))
    cW (Continuous.continuousOn (by fun_prop)) fun l hl => ⟨⟨zero_le_one, le_rfl⟩, hq l hl⟩

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
-- the proof chooses about ten constants, one after another
/-- If a family of plane maps moves the line `q = q₀` to a curve of negative energy, there are families of maps of the
plasma that lead to a lower energy, through states whose energy exceeds that of the equilibrium by as little as we
like. -/
theorem exists_lower_motion (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (hP : P.IsEquilibrium)
    (hS : P.IsStraight vert L₀ L₁ H) {q₀ y₀ : ℝ} (hq₀ : vert = false → q₀ ∈ Icc 0 H) {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {J : ℝ → ℝ} (hΨ : IsPlaneFamily vert L₀ H Ψ J) (hneg : planeEnergy P vert L₀ H y₀ Ψ J q₀ < 0) :
    ∀ ε > 0, ∃ Y, P.region.IsMotion Y ∧ P.energy (Y 1) < P.energy id ∧
      ∀ t ∈ Icc (0 : ℝ) 1, P.energy (Y t) ≤ P.energy id + ε := by
  intro ε hε
  have hΨ' := hΨ.toIsSheetFamily
  have hR := hS.region_eq
  -- the ranges of the coordinates
  obtain ⟨α, β, hαβ, hcross, hqαβ, hfar⟩ : ∃ α β : ℝ, α < β ∧ crossRange vert L₀ H q₀ = Icc α β ∧ q₀ ∈ Icc α β ∧
      ∀ q ∈ Icc α β, vert = true → |q - q₀| ≤ L₀ / 2 := by
    cases vert
    · exact ⟨0, H, hH, rfl, hq₀ rfl, by simp⟩
    · refine ⟨q₀ - L₀ / 2, q₀ + L₀ / 2, by linarith, rfl, ⟨by linarith, by linarith⟩, fun q hq _ => ?_⟩
      rw [abs_le]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨Λ, hΛ, halong⟩ : ∃ Λ : ℝ, 0 < Λ ∧ alongRange vert L₀ H = Icc 0 Λ := by
    cases vert
    · exact ⟨L₀, h₀, rfl⟩
    · exact ⟨H, hH, rfl⟩
  set B := planeBox vert L₀ H q₀ with hB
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
  have hK : IsCompact (place vert y₀ '' (B ×ˢ Icc (-(L₁ / 2)) (L₁ / 2))) :=
    (hBc.prod isCompact_Icc).image (continuous_place y₀)
  have hKD : place vert y₀ '' (B ×ˢ Icc (-(L₁ / 2)) (L₁ / 2)) ⊆ P.region.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hR, place_mem_iff]
    exact planeBox_height hp.1
  obtain ⟨Co, hCo0, hCo⟩ := hP.exists_outer_bound hK hKD
  -- the choice of the constants
  set F₀ := planeEnergy P vert L₀ H y₀ Ψ J q₀ with hF₀
  set e₀ := -F₀ / (4 * Λ) with he₀
  have he₀0 : 0 < e₀ := by rw [he₀]; exact div_pos (by linarith) (by linarith)
  set m₀ := -F₀ / 2 with hm₀
  have hm₀0 : 0 < m₀ := by rw [hm₀]; linarith
  obtain ⟨r₁, hr₁, hin⟩ := exists_innerW_close hP hS hΨ q₀ y₀ he₀0
  obtain ⟨r₂, hr₂, hline⟩ : ∃ r₂ > 0, ∀ q ∈ Icc α β, |q - q₀| < r₂ → ∀ l ∈ Icc 0 Λ,
      planeW P vert y₀ Ψ J 1 (q, l) ≤ planeW P vert y₀ Ψ J 1 (q₀, l) + e₀ := by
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
  obtain ⟨d, hd0, hd1, hdL, hdd₁, hdr₂, s1, s2, s3, s4, s5, s6⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 4 * d ≤ L₀ ∧ d < d₁ ∧
      d < r₂ ∧ M * d ^ 3 < L₁ / 8 ∧ M * d ^ 3 < r₁ ∧ Cm * d ^ 3 < r₁ ∧ Cm * d ^ 3 < 1 / 2 ∧
      (Cχ * ((Cf + 1) * M)) * d ^ 3 < 1 ∧ ((β - α) * (4 * C₀ + 2 * (L₁ / 2) * C₂)) * d ^ 4 < ε := by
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
    have e10 := eventually_small ((β - α) * (4 * C₀ + 2 * (L₁ / 2) * C₂)) hε four_ne_zero
    obtain ⟨d, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := (e0.and (e1.and (e2.and (e3.and (e4.and (e5.and
      (e6.and (e7.and (e8.and (e9.and e10)))))))))).exists
    simp only [pow_one, one_mul] at x1 x2 x3 x4
    exact ⟨d, x0, x1.le, x2.le, x3, x4, x5, x6, x7, x8, x9, x10⟩
  obtain ⟨h, hh, hh1, hh', hper, hnear, hfarh⟩ := hCh d hd0 hd1 hdL vert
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
  obtain ⟨Y, hY, hE⟩ := hloc.exists_energy hP hS h₀ (by linarith : (0 : ℝ) < L₁ / 4) (by linarith) hH q₀ y₀
  -- the energy of the lines
  let F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun t => ribbon Ψ J h κ χ (Real.smoothTransition t)
  let G : ℝ → ℝ → ℝ → ℝ := fun t q y => ∫ l in Icc 0 Λ, localW P vert y₀ (F t) ((q, l), y)
  have hτmem : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hcontW : ∀ t, ContinuousOn (localW P vert y₀ (F t)) {p | height vert p.1 ∈ Icc 0 H} :=
    fun t => continuousOn_localW hP hS hloc t
  have hboxmem : ∀ q ∈ Icc α β, ∀ l ∈ Icc 0 Λ, (q, l) ∈ B := fun q hq l hl => by rw [hBeq]; exact ⟨hq, hl⟩
  have hGcont : ∀ t, ContinuousOn (fun p : ℝ × ℝ => G t p.1 p.2) (Icc α β ×ˢ Icc (-(L₁ / 2)) (L₁ / 2)) := by
    intro t
    refine continuousOn_integral (isCompact_Icc.prod isCompact_Icc)
      (f := fun (p : ℝ × ℝ) l => localW P vert y₀ (F t) ((p.1, l), p.2)) ?_
    exact (hcontW t).comp (by fun_prop : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.2), p.1.2)) _)
      fun p hp => planeBox_height (hboxmem _ hp.1.1 _ hp.2)
  have hlcont : ∀ t, ∀ q ∈ Icc α β, ∀ y, ContinuousOn (fun l => localW P vert y₀ (F t) ((q, l), y)) (Icc 0 Λ) := by
    intro t q hq y
    exact (hcontW t).comp (by fun_prop : ContinuousOn (fun l : ℝ => ((q, l), y)) _)
      fun l hl => planeBox_height (hboxmem _ hq _ hl)
  -- in the ribbon the energy density is close to that of the plane map
  have hribbon : ∀ t, ∀ q ∈ Icc α β, ∀ l ∈ Icc 0 Λ, ∀ y, |y| ≤ h q →
      localW P vert y₀ (F t) ((q, l), y) ≤
        planeW P vert y₀ Ψ J (Real.smoothTransition t * κ (y / h q)) (q, l) + e₀ := by
    intro t q hq l hl y hy
    have hu := hboxmem q hq l hl
    have hs : y / h q ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos (hh0 q)]
      exact div_le_one_of_le₀ hy (hh0 q).le
    have hc : Real.smoothTransition t * κ (y / h q) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hτmem t).1 (hκ.core_mem _).1, mul_le_one₀ (hτmem t).2 (hκ.core_mem _).1 (hκ.core_mem _).2⟩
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
        ⟨mul_nonneg (hτmem t).1 (hκ.core_mem _).1, mul_le_one₀ (hτmem t).2 (hκ.core_mem _).1 (hκ.core_mem _).2⟩
      have x2 := hC₁ (_, (q, l)) ⟨hc, hboxmem q hq l hl⟩
      rw [Real.norm_eq_abs] at x2
      linarith [hribbon t q hq l hl y hy, le_abs_self (planeW P vert y₀ Ψ J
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
    have x4 : ∫ l in Icc 0 Λ, planeW P vert y₀ Ψ J 1 (q₀, l) = F₀ := by rw [hF₀, planeEnergy, halong]
    have x5 : 2 * e₀ * (Λ - 0) = -F₀ / 2 := by rw [he₀]; field_simp; ring
    rw [x4, x5] at x1
    have x6 : F₀ + -F₀ / 2 = -m₀ := by rw [hm₀]; ring
    rw [x6] at x1
    exact x1
  have hhY : ∀ q, h q ≤ L₁ / 2 := fun q => by linarith [hhy q]
  refine ⟨Y, hY, ?_, fun t ht => ?_⟩
  · have x1 := hE 1 (by simp)
    rw [hcross, halong] at x1
    have x2 := hneg₁ d hd0 hdd₁ h hh.continuous hh1 hhY hnear
      (fun q hq hqd => hfarh q hqd fun hv => hfar q hq hv) (G 1) (hGcont 1) (hbound₁ 1) (hbound₂ 1) hbound₃
    have x3 : P.energy (Y 1) - P.energy id < 0 := by rw [x1]; exact x2
    linarith
  · have x1 := hE t ht
    rw [hcross, halong] at x1
    have x2 := integral_le_of_ribbon_bounds hαβ.le hd0 hd1 hC₀0 hC₂0 hh.continuous hh1 hhY (hGcont t) (hbound₁ t)
      (hbound₂ t)
    have x3 : P.energy (Y t) - P.energy id ≤ (β - α) * (4 * C₀ + 2 * (L₁ / 2) * C₂) * d ^ 4 := by
      rw [x1]; exact x2
    linarith

end PlasmaEnergy
