-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.TheoremTwo

public section

/-!
# The energy change as a sum over field lines

Equation (6). Along a thin bundle of field lines with the flux `dΨ` the volume is `da = dΨ dt`, so the sum `∫ F_C dΨ` over the
lines is the integral of `F_C/T` over the volume, where `T` is the time of the line through a point.
-/

open scoped ContDiff ENNReal
open MeasureTheory Set Filter

namespace PlasmaEnergy

variable {P : Plasma}

namespace LineSum

open FieldLines TheoremTwo

variable {u u' : Space → ℝ≥0∞} {C : ℝ≥0∞} {c : ℝ → Space} {T s : ℝ}

/-! ### The mean value along a line as a measurable function -/

/-- The mean value of `u` along the motion from `a` over the time `n + 1`. -/
noncomputable def meanUpTo (P : Plasma) (u : Space → ℝ≥0∞) (n : ℕ) (a : Space) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℕ), along P u (t, a)

open Classical in
/-- The mean value of `u` along the line through `a`: over the whole line if the motion is defined for a finite time only, and
the limit of the mean values over long times otherwise. -/
noncomputable def mean (P : Plasma) (u : Space → ℝ≥0∞) (a : Space) : ℝ≥0∞ :=
  if life P a = ⊤ then limsup (fun n => meanUpTo P u n a) atTop else (∫⁻ t, along P u (t, a)) * (life P a)⁻¹

theorem measurable_uncurry_along (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell)
    (hu : Measurable u) : Measurable (Function.uncurry fun (a : Space) (t : ℝ) => along P u (t, a)) :=
  (measurable_along hF hb hu).comp measurable_swap

theorem measurable_mean (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (hu : Measurable u) :
    Measurable (mean P u) := by
  have h1 := measurable_uncurry_along hF hb hu
  have h2 : ∀ n, Measurable (meanUpTo P u n) := fun n => h1.lintegral_prod_right.const_mul _
  exact Measurable.ite ((measurable_life hF hb) (measurableSet_singleton ⊤)) (Measurable.limsup h2)
    (h1.lintegral_prod_right.mul (measurable_life hF hb).inv)

/-- On a closed line the motion is defined for all times, from every point. -/
theorem reach_all (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (hc : P.IsLine c T)
    (h0 : c 0 ∉ P.region.held) (hT : c T - c 0 ∈ P.region.periods) (hs : s ∈ Icc 0 T) (t : ℝ) : (t, c s) ∈ reach P := by
  obtain ⟨h1, h2, -⟩ := reach_of_closed hF hb hc h0 hT
  rw [← h2 s hs]
  exact (move_add hF hb (h1 s)).1.2 (h1 _)

theorem line_add (hc : P.IsLine c T) (hu : Measurable u) (huu : ∀ a, u a + u' a = C) :
    (∫⁻ t in Icc 0 T, u (c t)) + ∫⁻ t in Icc 0 T, u' (c t) = C * ENNReal.ofReal T := by
  have h1 : AEMeasurable c (volume.restrict (Icc 0 T)) := (continuousOn_line hc).aemeasurable measurableSet_Icc
  have h2 : AEMeasurable (fun t => u (c t)) (volume.restrict (Icc 0 T)) := hu.comp_aemeasurable h1
  rw [← lintegral_add_left' h2]
  simp only [huu, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero]

theorem meanUpTo_add (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (hu : Measurable u)
    (huu : ∀ a, u a + u' a = C) {a : Space} (ha : ∀ t, (t, a) ∈ reach P) (n : ℕ) :
    meanUpTo P u n a + meanUpTo P u' n a = C := by
  have h1 : Measurable fun t : ℝ => along P u (t, a) := (measurable_along hF hb hu).comp measurable_prodMk_right
  have h2 : ∀ t, along P u (t, a) + along P u' (t, a) = C := fun t => by
    rw [along, along, indicator_of_mem (ha t), indicator_of_mem (ha t), huu]
  rw [meanUpTo, meanUpTo, ← mul_add, ← lintegral_add_left h1]
  simp only [h2, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_natCast]
  rw [mul_comm C, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- On a closed line the mean values over long times converge to the mean value over the line. The upper bound holds for `u`
and for `C - u`, so it gives the lower bound as well. -/
theorem tendsto_meanUpTo (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (hc : P.IsLine c T)
    (h0 : c 0 ∉ P.region.held) (hT : c T - c 0 ∈ P.region.periods) (hs : s ∈ Icc 0 T) (hu : Measurable u)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a)
    (hper' : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u' (a + p) = u' a) (hC : C ≠ ⊤)
    (huu : ∀ a, u a + u' a = C) : Tendsto (fun n => meanUpTo P u n (c s)) atTop
      (nhds ((∫⁻ t in Icc 0 T, u (c t)) * (ENNReal.ofReal T)⁻¹)) := by
  have hTp := hc.pos
  have hT0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hTp).ne'
  have hsum := line_add hc hu huu
  have hCT : C * ENNReal.ofReal T ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hI : ∫⁻ t in Icc 0 T, u (c t) ≠ ⊤ := ne_top_of_le_ne_top hCT (hsum ▸ le_self_add)
  have hI' : ∫⁻ t in Icc 0 T, u' (c t) ≠ ⊤ := ne_top_of_le_ne_top hCT (hsum ▸ le_add_self)
  have he : ∀ J : ℝ≥0∞, J ≠ ⊤ → Tendsto (fun n : ℕ => ENNReal.ofReal (1 / T + 2 / (n + 1 : ℕ)) * J) atTop
      (nhds (J * (ENNReal.ofReal T)⁻¹)) := by
    intro J hJ
    have h4 : Tendsto (fun n : ℕ => 1 / T + 2 / ((n + 1 : ℕ) : ℝ)) atTop (nhds (1 / T + 0)) :=
      tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1))
    have h5 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h4) (Or.inr hJ)
    have h6 : ENNReal.ofReal (1 / T + 0) * J = J * (ENNReal.ofReal T)⁻¹ := by
      rw [add_zero, one_div, ENNReal.ofReal_inv_of_pos hTp, mul_comm]
    rwa [h6] at h5
  have hlow : ∀ n : ℕ, C - ENNReal.ofReal (1 / T + 2 / (n + 1 : ℕ)) * ∫⁻ t in Icc 0 T, u' (c t) ≤
      meanUpTo P u n (c s) := fun n => by
    rw [tsub_le_iff_right]
    calc C = meanUpTo P u n (c s) + meanUpTo P u' n (c s) :=
          (meanUpTo_add hF hb hu huu (reach_all hF hb hc h0 hT hs) n).symm
      _ ≤ _ := add_le_add le_rfl (mean_of_closed hF hb hc h0 hT hs hper' n)
  have hlim : C - (∫⁻ t in Icc 0 T, u' (c t)) * (ENNReal.ofReal T)⁻¹ =
      (∫⁻ t in Icc 0 T, u (c t)) * (ENNReal.ofReal T)⁻¹ := by
    refine (ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top hI' (ENNReal.inv_ne_top.2 hT0)) ?_).symm
    rw [← add_mul, hsum, mul_assoc, ENNReal.mul_inv_cancel hT0 ENNReal.ofReal_ne_top, mul_one]
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := C) (f := atTop (α := ℕ))) (he _ hI') (Or.inl hC)
  rw [hlim] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl (he _ hI) hlow
    fun n => mean_of_closed hF hb hc h0 hT hs hper n

/-- The function `mean P u` has the mean value of `u` over the line at every point of a line that is not held. -/
theorem mean_line (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) (hc : P.IsLine c T)
    (hs : s ∈ Icc 0 T) (hh : c s ∉ P.region.held) (hu : Measurable u)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u (a + p) = u a)
    (hper' : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, u' (a + p) = u' a) (hC : C ≠ ⊤)
    (huu : ∀ a, u a + u' a = C) : mean P u (c s) = (∫⁻ t in Icc 0 T, u (c t)) * (ENNReal.ofReal T)⁻¹ := by
  rcases hc.ends with ⟨h0, hT⟩ | ⟨h0, hT, -⟩
  · have hs' : s ∈ Ioo 0 T := by
      refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
      · rintro rfl; exact hh h0
      · rintro rfl; exact hh hT
    have h1 := life_of_tied hF hc h0 hT hs'
    rw [mean, ite_eq_right (by rw [h1]; exact ENNReal.ofReal_ne_top), h1, lintegral_of_tied hF hc h0 hT hs']
  · have h1 : life P (c s) = ⊤ := by
      have h2 : {t | (t, c s) ∈ reach P} = univ := eq_univ_of_forall (reach_all hF hb hc h0 hT hs)
      rw [life, h2, Real.volume_univ]
    rw [mean, ite_eq_left h1]
    exact (tendsto_meanUpTo hF hb hc h0 hT hs hu hper hper' hC huu).limsup_eq

/-- For a continuous periodic function `h` there is a bounded measurable function whose value at every point of a line that is
not held is the mean value of `h` over the line. -/
theorem exists_lineMean (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {h : Space → ℝ}
    (hh : ContinuousOn h P.region.carrier)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, h (a + p) = h a) :
    ∃ (f : Space → ℝ) (M : ℝ), Measurable f ∧ (∀ a, |f a| ≤ M) ∧ ∀ c T, P.IsLine c T → ∀ s ∈ Icc 0 T,
      c s ∉ P.region.held → f (c s) = (∫ t in (0 : ℝ)..T, h (c t)) / T := by
  classical
  have hG := hF.regular
  obtain ⟨M, hM0, hM⟩ := exists_bound hG hb hh hper
  set v : Space → ℝ := P.region.carrier.piecewise h fun _ => 0 with hv
  have hvm : Measurable v := hh.measurable_piecewise continuousOn_const hG.measurableSet_carrier
  have hvD : ∀ a ∈ P.region.carrier, v a = h a := fun a ha => piecewise_eq_of_mem _ _ _ ha
  have hvM : ∀ a, -M ≤ v a ∧ v a ≤ M := fun a => by
    by_cases ha : a ∈ P.region.carrier
    · rw [hvD a ha]; exact abs_le.1 (Real.norm_eq_abs (h a) ▸ hM a ha)
    · rw [hv, piecewise_eq_of_notMem _ _ _ ha]; constructor <;> linarith
  have hvp : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, v (a + p) = v a := fun a ha p hp => by
    rw [hvD a ha, hvD _ (hG.add_mem a ha p hp), hper a ha p hp]
  have hu : Measurable fun a => ENNReal.ofReal (M - v a) := (measurable_const.sub hvm).ennreal_ofReal
  have huu : ∀ a, ENNReal.ofReal (M - v a) + ENNReal.ofReal (M + v a) = ENNReal.ofReal (2 * M) := fun a => by
    rw [← ENNReal.ofReal_add (by linarith [(hvM a).2]) (by linarith [(hvM a).1])]
    congr 1; ring
  refine ⟨fun a => max (-M) (min M (M - (mean P (fun a => ENNReal.ofReal (M - v a)) a).toReal)), M,
    measurable_const.max (measurable_const.min (measurable_const.sub (measurable_mean hF hb hu).ennreal_toReal)),
    fun a => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun c T hc s hs hsh => ?_⟩
  have hT := hc.pos
  have hfc : ContinuousOn (fun t => h (c t)) (Icc 0 T) := hh.comp (continuousOn_line hc) hc.mem
  have i1 : IntegrableOn (fun t => M - h (c t)) (Icc 0 T) := (continuousOn_const.sub hfc).integrableOn_Icc
  have h2 : ∫⁻ t in Icc 0 T, ENNReal.ofReal (M - v (c t)) = ENNReal.ofReal (M * T - ∫ t in (0 : ℝ)..T, h (c t)) := by
    rw [setLIntegral_congr_fun (g := fun t => ENNReal.ofReal (M - h (c t))) measurableSet_Icc
        fun t ht => by simp only [hvD _ (hc.mem t ht)], ← ofReal_integral_eq_lintegral_ofReal i1
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => by
          have := (hvM (c t)).2
          rw [hvD _ (hc.mem t ht)] at this
          exact sub_nonneg.2 this)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hfc.intervalIntegrable_of_Icc hT.le), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have h3 : |∫ t in (0 : ℝ)..T, h (c t)| ≤ M * T := by
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun t => h (c t)) (C := M)
      fun t ht => hM _ (hc.mem t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hT.le] at ht)))
    rwa [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h4
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have h6 : (mean P (fun a => ENNReal.ofReal (M - v a)) (c s)).toReal = M - (∫ t in (0 : ℝ)..T, h (c t)) / T := by
    rw [mean_line hF hb hc hs hsh hu (fun a ha p hp => by rw [hvp a ha p hp])
        (u' := fun a => ENNReal.ofReal (M + v a)) (fun a ha p hp => by rw [hvp a ha p hp]) ENNReal.ofReal_ne_top huu, h2,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hT.le]
    field_simp
  have h7 : (∫ t in (0 : ℝ)..T, h (c t)) / T ≤ M := (div_le_iff₀ hT).2 h5
  have h8 : -M ≤ (∫ t in (0 : ℝ)..T, h (c t)) / T := (le_div_iff₀ hT).2 (by linarith)
  simp only
  rw [h6, sub_sub_cancel, min_eq_right h7, max_eq_right h8]

/-! ### The integral of the mean values -/

/-- One half of the equality of the two integrals. -/
theorem integral_le_of_means (hF : P.region.IsFlux P.field) (hb : Bornology.IsBounded P.region.cell) {h f : Space → ℝ}
    (hh : ContinuousOn h P.region.carrier)
    (hper : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, h (a + p) = h a) {M : ℝ} (hf : Measurable f)
    (hfM : ∀ a, |f a| ≤ M) (hl : ∀ᵐ a ∂volume.restrict P.region.cell, ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T ∧
      f a = (∫ t in (0 : ℝ)..T, h (c t)) / T) :
    IntegrableOn f P.region.cell ∧ ∫ a in P.region.cell, f a ≤ ∫ a in P.region.cell, h a := by
  have hvol : volume P.region.cell ≠ ⊤ := hb.measure_lt_top.ne
  have i1 : IntegrableOn h P.region.cell := hF.regular.integrableOn_cell hb hh
  have i2 : IntegrableOn (fun _ : Space => M) P.region.cell := integrableOn_const hvol
  have i3 : IntegrableOn f P.region.cell :=
    Measure.integrableOn_of_bounded hvol hf.aestronglyMeasurable (Eventually.of_forall hfM)
  have h0 : ∀ a, 0 ≤ M - f a := fun a => sub_nonneg.2 (abs_le.1 (hfM a)).2
  have h1 := neg_integral_le_of_ae_lines hF hb (f := fun a => h a - M) (hh.sub continuousOn_const)
    (fun a ha p hp => by simp only [hper a ha p hp]) (g := fun a => ENNReal.ofReal (M - f a))
    (measurable_const.sub hf).ennreal_ofReal (by
      filter_upwards [hl] with a ⟨c, T, hc, ha, he⟩
      refine ⟨c, T, hc, ha, ENNReal.ofReal_le_ofReal (le_of_eq ?_)⟩
      have hT := hc.pos
      have hfc : ContinuousOn (fun t => h (c t)) (Icc 0 T) := hh.comp (continuousOn_line hc) hc.mem
      rw [intervalIntegral.integral_sub (hfc.intervalIntegrable_of_Icc hT.le) intervalIntegrable_const,
        intervalIntegral.integral_const, he, sub_zero, smul_eq_mul]
      field_simp
      ring)
  have i4 : IntegrableOn (fun a => M - f a) P.region.cell := i2.sub i3
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (Eventually.of_forall h0),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0), integral_sub i1 i2, integral_sub i2 i3] at h1
  exact ⟨i3, by linarith⟩

end LineSum

open LineSum TheoremTwo in
/-- **Equation (6).** Let a plasma be in equilibrium in a region with a bounded cell, and let almost every point lie on a field
line that closes or ends on held walls. For every admissible map `X` the change of the energy is the sum of the energies
`F_C[X|_C, J|_C]` of the single lines, `W[X] - W[id] = ∫ F_C dΨ = ∫ (F_C/T) da`: the integrand `f` has the value `F_C/T` at every
point between the ends of a line `c` with the time `T`. -/
theorem energy_sub_eq_sum_lines (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell) (hL : P.LinesClose)
    {X : Space → Space} (hX : P.region.IsAdmissible X) :
    ∃ f : Space → ℝ, IntegrableOn f P.region.cell ∧
      (∀ c T, P.IsLine c T → ∀ t ∈ Ioo 0 T,
        f (c t) = P.lineEnergy c T (fun r => X (c r)) (fun r => (fderiv ℝ X (c r)).det) / T) ∧
      P.energy X - P.energy id = ∫ a in P.region.cell, f a := by
  have hF := hP.toIsBalanced.isFlux
  have hG := hF.regular
  have hh := hP.continuousOn_w hX.1
  have hper := hP.w_map_periodic hX.1
  obtain ⟨f, M, hf, hfM, hl⟩ := exists_lineMean hF hb hh hper
  have hheld : ∀ᵐ a ∂volume.restrict P.region.cell, a ∉ P.region.held :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_mono_null hG.held_subset hG.volume_frontier))
  have hlines : ∀ᵐ a ∂volume.restrict P.region.cell, ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T ∧
      f a = (∫ t in (0 : ℝ)..T, P.w (c t) (X (c t)) (fderiv ℝ X (c t) (P.field (c t))) (fderiv ℝ X (c t)).det) / T := by
    filter_upwards [ae_mono (Measure.restrict_mono hG.cell_subset le_rfl) hL, hheld]
      with a ⟨c, T, hc, s, hs, hsa⟩ hah
    subst hsa
    exact ⟨c, T, hc, ⟨s, hs, rfl⟩, hl c T hc s hs hah⟩
  obtain ⟨h1, h2⟩ := integral_le_of_means hF hb hh hper hf hfM hlines
  refine ⟨f, h1, fun c T hc t ht => ?_, ?_⟩
  · rw [hl c T hc t (Ioo_subset_Icc_self ht) (hc.inner_notMem_held t ht),
      lineEnergy_of_isAdmissible hP.toIsBalanced hX hc]
  · rw [hP.energy_sub_energy_id hb hX.1]
    refine le_antisymm ?_ h2
    obtain ⟨-, h3⟩ := integral_le_of_means hF hb (f := fun a => -f a) hh.neg
      (fun a ha p hp => congrArg Neg.neg (hper a ha p hp)) (M := M) hf.neg (fun a => by rw [abs_neg]; exact hfM a) (by
        filter_upwards [hlines] with a ⟨c, T, hc, ha, he⟩
        refine ⟨c, T, hc, ha, ?_⟩
        rw [he, ← neg_div, ← intervalIntegral.integral_neg]
        rfl)
    simp only [Pi.neg_apply, integral_neg] at h3
    exact neg_le_neg_iff.1 h3

end PlasmaEnergy
