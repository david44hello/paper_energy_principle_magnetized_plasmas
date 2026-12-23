-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.PlaneEnergy
public import PlasmaEnergy.Smoothing
public import PlasmaEnergy.Tent

public section

/-!
# From a curve of negative energy to a family of plane maps: vertical field
-/

open scoped ContDiff Topology NNReal
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace VerticalCurve

/-! ## Piecewise smooth functions -/

section Piecewise

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → F}

/-- A smooth function is Lipschitz near every point. -/
theorem exists_lipschitz_near {g : ℝ → F} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K g (Ioo (t - r) (t + r)) := by
  obtain ⟨K, s, hs, hK⟩ := (hg.contDiffAt (x := t)).of_le (m := 1) (by simp) |>.exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  rw [Real.ball_eq_Ioo] at hrs
  exact ⟨K, r, hr, hK.mono hrs⟩

omit [NormedSpace ℝ F] in
theorem lipschitzOnWith_congr {K : ℝ≥0} {g : ℝ → F} {A : Set ℝ} (hg : LipschitzOnWith K g A) (h : EqOn f g A) :
    LipschitzOnWith K f A := fun x hx y hy => by
  rw [h hx, h hy]
  exact hg hx hy

omit [NormedSpace ℝ F] in
/-- If two Lipschitz pieces meet continuously at `t`, the function is Lipschitz near `t`. -/
theorem lipschitzOnWith_glue {K₁ K₂ : ℝ≥0} {A : Set ℝ} {t : ℝ}
    (h₁ : LipschitzOnWith K₁ f (A ∩ Iic t)) (h₂ : LipschitzOnWith K₂ f (A ∩ Ici t)) (ht : t ∈ A) :
    LipschitzOnWith (max K₁ K₂) f A := by
  have key : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → dist (f x) (f y) ≤ (max K₁ K₂ : ℝ≥0) * dist x y := by
    intro x hx y hy hxy
    have e1 : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
    have e2 : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
    rcases le_total y t with hyt | hty
    · exact (h₁.dist_le_mul x ⟨hx, hxy.trans hyt⟩ y ⟨hy, hyt⟩).trans (mul_le_mul_of_nonneg_right e1 dist_nonneg)
    rcases le_total t x with htx | hxt
    · exact (h₂.dist_le_mul x ⟨hx, htx⟩ y ⟨hy, hty⟩).trans (mul_le_mul_of_nonneg_right e2 dist_nonneg)
    have h3 := (h₁.dist_le_mul x ⟨hx, hxt⟩ t ⟨ht, le_refl _⟩).trans
      (mul_le_mul_of_nonneg_right e1 dist_nonneg)
    have h4 := (h₂.dist_le_mul t ⟨ht, le_refl _⟩ y ⟨hy, hty⟩).trans
      (mul_le_mul_of_nonneg_right e2 dist_nonneg)
    have h5 : dist x y = dist x t + dist t y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      ring
    calc dist (f x) (f y) ≤ dist (f x) (f t) + dist (f t) (f y) := dist_triangle _ _ _
      _ ≤ _ := by rw [h5, mul_add]; exact add_le_add h3 h4
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h | h
  · exact key x hx y hy h
  · rw [dist_comm, dist_comm x]; exact key y hy x hx h

/-- To the right of a point of `[0, T)` a continuous piecewise smooth function is Lipschitz, the point included. -/
theorem exists_lipschitz_right (hf : PiecewiseSmooth T f) (hc : ContinuousOn f (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K f (Ico t (t + r) ∩ Icc 0 T) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · refine ⟨0, 1, one_pos, ?_⟩
    intro x hx y hy
    have h1 : x = t := le_antisymm hx.2.2 hx.1.1
    have h2 : y = t := le_antisymm hy.2.2 hy.1.1
    simp [h1, h2]
  obtain ⟨g, hg, hfg⟩ := hf.1 t ⟨ht.1, hlt⟩
  obtain ⟨K, r, hr, hK⟩ := exists_lipschitz_near hg t
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hfg
  have hut : t < u := hu
  have e1 : f t = g t := by
    have h1 : Tendsto f (𝓝[>] t) (𝓝 (f t)) := by
      refine (hc t ht).mono_left ?_
      refine le_inf inf_le_left ?_
      rw [le_principal_iff]
      exact mem_of_superset (Ioo_mem_nhdsGT hlt) fun x hx => ⟨ht.1.trans hx.1.le, hx.2.le⟩
    have h2 : Tendsto f (𝓝[>] t) (𝓝 (g t)) :=
      ((hg.continuous.tendsto t).mono_left nhdsWithin_le_nhds).congr' (hfg.mono fun _ h => h.symm)
    exact tendsto_nhds_unique h1 h2
  refine ⟨K, min r (u - t), lt_min hr (sub_pos.2 hut), ?_⟩
  have e2 : EqOn f g (Ico t (t + min r (u - t)) ∩ Icc 0 T) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1.1 with rfl | h
    · exact e1
    · exact hu' ⟨h, by linarith [hx.1.2, min_le_right r (u - t)]⟩
  refine lipschitzOnWith_congr (hK.mono fun x hx => ?_) e2
  exact ⟨by linarith [hx.1.1], by linarith [hx.1.2, min_le_left r (u - t)]⟩

/-- To the left of a point of `(0, T]` a continuous piecewise smooth function is Lipschitz, the point included. -/
theorem exists_lipschitz_left (hf : PiecewiseSmooth T f) (hc : ContinuousOn f (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K f (Ioc (t - r) t ∩ Icc 0 T) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · refine ⟨0, 1, one_pos, ?_⟩
    intro x hx y hy
    have h1 : x = 0 := le_antisymm hx.1.2 hx.2.1
    have h2 : y = 0 := le_antisymm hy.1.2 hy.2.1
    simp [h1, h2]
  obtain ⟨g, hg, hfg⟩ := hf.2 t ⟨hlt, ht.2⟩
  obtain ⟨K, r, hr, hK⟩ := exists_lipschitz_near hg t
  obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hfg
  have hut : u < t := hu
  have e1 : f t = g t := by
    have h1 : Tendsto f (𝓝[<] t) (𝓝 (f t)) := by
      refine (hc t ht).mono_left ?_
      refine le_inf inf_le_left ?_
      rw [le_principal_iff]
      exact mem_of_superset (Ioo_mem_nhdsLT hlt) fun x hx => ⟨hx.1.le, hx.2.le.trans ht.2⟩
    have h2 : Tendsto f (𝓝[<] t) (𝓝 (g t)) :=
      ((hg.continuous.tendsto t).mono_left nhdsWithin_le_nhds).congr' (hfg.mono fun _ h => h.symm)
    exact tendsto_nhds_unique h1 h2
  refine ⟨K, min r (t - u), lt_min hr (sub_pos.2 hut), ?_⟩
  have e2 : EqOn f g (Ioc (t - min r (t - u)) t ∩ Icc 0 T) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1.2 with rfl | h
    · exact e1
    · exact hu' ⟨by linarith [hx.1.1, min_le_right r (t - u)], h⟩
  refine lipschitzOnWith_congr (hK.mono fun x hx => ?_) e2
  exact ⟨by linarith [hx.1.1, min_le_left r (t - u)], by linarith [hx.1.2]⟩

/-- A continuous piecewise smooth function on `[0, T]` is Lipschitz. -/
theorem exists_lipschitzOnWith (hf : PiecewiseSmooth T f) (hc : ContinuousOn f (Icc 0 T)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 T) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t ht => ?_
  obtain ⟨K₁, r₁, hr₁, h₁⟩ := exists_lipschitz_right hf hc ht
  obtain ⟨K₂, r₂, hr₂, h₂⟩ := exists_lipschitz_left hf hc ht
  refine ⟨max K₂ K₁, Ioo (t - r₂) (t + r₁) ∩ Icc 0 T, ?_, ?_⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))) self_mem_nhdsWithin
  · refine lipschitzOnWith_glue (t := t) (h₂.mono ?_) (h₁.mono ?_) ⟨⟨by linarith, by linarith⟩, ht⟩
    · rintro x ⟨⟨hx, hx'⟩, hxt⟩
      exact ⟨⟨hx.1, hxt⟩, hx'⟩
    · rintro x ⟨⟨hx, hx'⟩, hxt⟩
      exact ⟨⟨hxt, hx.2⟩, hx'⟩

/-- A piecewise smooth function on `[0, T]` is measurable. -/
theorem aestronglyMeasurable_of_piecewiseSmooth (hf : PiecewiseSmooth T f) :
    AEStronglyMeasurable f (volume.restrict (Icc 0 T)) := by
  refine isCompact_Icc.induction_on (p := fun s => AEStronglyMeasurable f (volume.restrict s)) (by simp)
    (fun s t hst ht => ht.mono_set hst) (fun s t hs ht => aestronglyMeasurable_union_iff.2 ⟨hs, ht⟩) fun t ht => ?_
  have hR : ∃ r > 0, AEStronglyMeasurable f (volume.restrict (Ioo t (t + r) ∩ Icc 0 T)) := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · refine ⟨1, one_pos, ?_⟩
      have : Ioo t (t + 1) ∩ Icc 0 t = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false]; intro h; linarith
      simp [this]
    obtain ⟨g, hg, hfg⟩ := hf.1 t ⟨ht.1, hlt⟩
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hfg
    refine ⟨u - t, sub_pos.2 hu, ?_⟩
    refine AEStronglyMeasurable.mono_set (t := Ioo t u) (fun x hx => ⟨hx.1.1, by linarith [hx.1.2]⟩) ?_
    refine hg.continuous.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (hu' hx).symm
  have hL : ∃ r > 0, AEStronglyMeasurable f (volume.restrict (Ioo (t - r) t ∩ Icc 0 T)) := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · refine ⟨1, one_pos, ?_⟩
      have : Ioo ((0 : ℝ) - 1) 0 ∩ Icc 0 T = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false]; intro h; linarith
      rw [this, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure f
    obtain ⟨g, hg, hfg⟩ := hf.2 t ⟨hlt, ht.2⟩
    obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hfg
    refine ⟨t - u, sub_pos.2 hu, ?_⟩
    refine AEStronglyMeasurable.mono_set (t := Ioo u t) (fun x hx => ⟨by linarith [hx.1.1], hx.1.2⟩) ?_
    refine hg.continuous.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (hu' hx).symm
  obtain ⟨r₁, hr₁, h₁⟩ := hR
  obtain ⟨r₂, hr₂, h₂⟩ := hL
  refine ⟨Ioo (t - r₂) (t + r₁) ∩ Icc 0 T,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))) self_mem_nhdsWithin, ?_⟩
  have h₃ : AEStronglyMeasurable f (volume.restrict {t}) := by
    have : volume.restrict ({t} : Set ℝ) = 0 := Measure.restrict_eq_zero.2 (by simp)
    simp [this]
  refine AEStronglyMeasurable.mono_set ?_
    (aestronglyMeasurable_union_iff.2 ⟨aestronglyMeasurable_union_iff.2 ⟨h₂, h₃⟩, h₁⟩)
  rintro x ⟨hx, hx'⟩
  rcases lt_trichotomy x t with h | h | h
  · exact Or.inl (Or.inl ⟨⟨hx.1, h⟩, hx'⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨⟨h, hx.2⟩, hx'⟩

/-- A change of the unit of time. -/
theorem piecewiseSmooth_div (hf : PiecewiseSmooth T f) {b : ℝ} (hb : 0 < b) :
    PiecewiseSmooth (b * T) fun l => f (l / b) := by
  have hcont : Continuous fun l : ℝ => l / b := by fun_prop
  constructor
  · intro t ht
    obtain ⟨g, hg, hfg⟩ := hf.1 (t / b) ⟨div_nonneg ht.1 hb.le, by rw [div_lt_iff₀ hb, mul_comm]; exact ht.2⟩
    refine ⟨fun l => g (l / b), by fun_prop, ?_⟩
    have h1 : Tendsto (fun l : ℝ => l / b) (𝓝[>] t) (𝓝[>] (t / b)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto t).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with l hl using div_lt_div_of_pos_right hl hb⟩
    exact h1.eventually hfg
  · intro t ht
    obtain ⟨g, hg, hfg⟩ := hf.2 (t / b) ⟨div_pos ht.1 hb, by rw [div_le_iff₀ hb, mul_comm]; exact ht.2⟩
    refine ⟨fun l => g (l / b), by fun_prop, ?_⟩
    have h1 : Tendsto (fun l : ℝ => l / b) (𝓝[<] t) (𝓝[<] (t / b)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto t).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with l hl using div_lt_div_of_pos_right hl hb⟩
    exact h1.eventually hfg

end Piecewise

/-! ## Smooth profiles of negative energy -/

section Profile

/-- Dominated convergence for the energy of a profile. -/
theorem tendsto_integral_profile {H κ m M V : ℝ} (hm : 0 < m) {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G)
    {u z v j : ℕ → ℝ → ℝ} {u₀ z₀ v₀ j₀ : ℝ → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Icc 0 H)))
    (hz : ∀ n, AEStronglyMeasurable (z n) (volume.restrict (Icc 0 H)))
    (hv : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc 0 H)))
    (hj : ∀ n, AEStronglyMeasurable (j n) (volume.restrict (Icc 0 H)))
    (hb : ∀ᶠ n in atTop, ∀ l ∈ Icc 0 H, u n l ∈ Icc 0 H ∧ z n l ∈ Icc 0 H ∧ |v n l| ≤ V ∧ j n l ∈ Icc m M)
    (hu₀ : ∀ᵐ l ∂volume.restrict (Icc 0 H), Tendsto (fun n => u n l) atTop (𝓝 (u₀ l)))
    (hz₀ : ∀ᵐ l ∂volume.restrict (Icc 0 H), Tendsto (fun n => z n l) atTop (𝓝 (z₀ l)))
    (hv₀ : ∀ᵐ l ∂volume.restrict (Icc 0 H), Tendsto (fun n => v n l) atTop (𝓝 (v₀ l)))
    (hj₀ : ∀ᵐ l ∂volume.restrict (Icc 0 H), Tendsto (fun n => j n l) atTop (𝓝 (j₀ l)))
    (hjm : ∀ l ∈ Icc 0 H, m ≤ j₀ l) :
    Tendsto (fun n => ∫ l in Icc 0 H, (G (u n l, z n l, j n l) + κ * v n l ^ 2 / j n l)) atTop
      (𝓝 (∫ l in Icc 0 H, (G (u₀ l, z₀ l, j₀ l) + κ * v₀ l ^ 2 / j₀ l))) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := H)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := H)).prod (isCompact_Icc (a := m) (b := M)))).exists_bound_of_continuousOn
      hG.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C + |κ| * V ^ 2 / m) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    exact (hG.comp_aestronglyMeasurable ((hu n).prodMk ((hz n).prodMk (hj n)))).add
      ((((hv n).pow 2).const_mul κ).aemeasurable.div (hj n).aemeasurable).aestronglyMeasurable
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    obtain ⟨h1, h2, h3, h4⟩ := hn l hl
    refine (norm_add_le _ _).trans (add_le_add (hC (u n l, z n l, j n l) ⟨h1, h2, h4⟩) ?_)
    have h5 : 0 < j n l := hm.trans_le h4.1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h5, abs_pow]
    have h6 : |v n l| ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)) hm h4.1
  · exact integrable_const _
  · filter_upwards [hu₀, hz₀, hv₀, hj₀, ae_restrict_mem measurableSet_Icc] with l h1 h2 h3 h4 hl
    have h5 : j₀ l ≠ 0 := (hm.trans_le (hjm l hl)).ne'
    exact ((hG.tendsto _).comp (h1.prodMk_nhds (h2.prodMk_nhds h4))).add (((h3.pow 2).const_mul κ).div h4 h5)

/-- A profile that is compressed a little towards the middle of the layer. It is the identity near the plates, and its
energy is still negative. -/
theorem exists_compressed {H κ m M : ℝ} (hH : 0 < H) (hm : 0 < m) (hm1 : m ≤ 1) (hM : 1 ≤ M) {G : ℝ × ℝ × ℝ → ℝ}
    (hG : Continuous G) (hG1 : ∀ l ∈ Icc 0 H, G (l, l, 1) + κ = 0) {D j : ℝ → ℝ} {K : ℝ≥0} (hD : LipschitzWith K D)
    (h0 : ∀ l, l ≤ 0 ∨ H ≤ l → D l = 0) (hmaps : ∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H) (hj : Measurable j)
    (hjm : ∀ l, j l ∈ Icc m M)
    (hneg : ∫ l in Icc 0 H, (G (l, l + D l, j l) + κ * (1 + deriv D l) ^ 2 / j l) < 0) :
    ∃ (d : ℝ) (D₁ j₁ : ℝ → ℝ), 0 < d ∧ d < H / 2 ∧ LipschitzWith K D₁ ∧ (∀ l, l ≤ d ∨ H - d ≤ l → D₁ l = 0) ∧
      (∀ l, min l d ≤ l + D₁ l ∧ l + D₁ l ≤ max l (H - d)) ∧ Measurable j₁ ∧ (∀ l, j₁ l ∈ Icc m M) ∧
      (∀ l, l < d ∨ H - d < l → j₁ l = 1) ∧
      ∫ l in Icc 0 H, (G (l, l + D₁ l, j₁ l) + κ * (1 + deriv D₁ l) ^ 2 / j₁ l) < 0 := by
  -- the ratio of compression and the margin
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  let d : ℕ → ℝ := fun n => H * (1 - r n) / 2
  have hr0 : ∀ n, 0 < r n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    simp only [r]; linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [r]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [r] using h1.const_sub 1
  have hdt : Tendsto d atTop (𝓝 0) := by
    have h1 := ((hrt.const_sub 1).const_mul H).div_const 2
    simpa [d] using h1
  have hDb : ∀ l, |1 + deriv D l| ≤ 1 + K := fun l => by
    refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
    exact norm_deriv_le_of_lipschitz hD
  have hlim : Tendsto (fun n => ∫ l in Icc 0 H, (G (d n + r n * l, d n + r n * (l + D l), j l)
      + κ * (1 + deriv D l) ^ 2 / j l)) atTop
      (𝓝 (∫ l in Icc 0 H, (G (l, l + D l, j l) + κ * (1 + deriv D l) ^ 2 / j l))) := by
    have hDc := hD.continuous
    refine tendsto_integral_profile (M := M) (V := 1 + K) (u := fun n l => d n + r n * l)
      (z := fun n l => d n + r n * (l + D l)) (v := fun _ l => 1 + deriv D l) (j := fun _ => j)
      (u₀ := fun l => l) (z₀ := fun l => l + D l) (v₀ := fun l => 1 + deriv D l) (j₀ := j) hm hG
      (fun n => (by fun_prop : Continuous fun l => d n + r n * l).aestronglyMeasurable)
      (fun n => (by fun_prop : Continuous fun l => d n + r n * (l + D l)).aestronglyMeasurable)
      (fun n => ((measurable_deriv D).const_add 1).aestronglyMeasurable)
      (fun n => hj.aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_ fun l _ => (hjm l).1
    · refine Eventually.of_forall fun n l hl => ?_
      have key : ∀ x ∈ Icc 0 H, d n + r n * x ∈ Icc 0 H := by
        intro x hx
        have e1 := mul_nonneg (hr0 n).le hx.1
        have e2 := mul_le_mul_of_nonneg_left hx.2 (hr0 n).le
        have e3 := mul_pos hH (sub_pos.2 (hr1 n))
        constructor <;> simp only [d] <;> linarith
      exact ⟨key l hl, key _ (hmaps l hl), hDb l, hjm l⟩
    · refine Eventually.of_forall fun l => ?_
      simpa using hdt.add (hrt.mul_const l)
    · refine Eventually.of_forall fun l => ?_
      simpa using hdt.add (hrt.mul_const (l + D l))
    · exact Eventually.of_forall fun l => tendsto_const_nhds
    · exact Eventually.of_forall fun l => tendsto_const_nhds
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hneg)).exists
  have hr := hr0 n
  have hr' := hr1 n
  have hd0 : 0 < d n := div_pos (mul_pos hH (sub_pos.2 hr')) two_pos
  have hdH : d n + r n * H = H - d n := by simp only [d]; ring
  have hd2 : d n < H / 2 := by nlinarith [mul_pos hr hH]
  generalize hρ : r n = ρ at *
  generalize hδ : d n = δ at *
  clear hρ hδ hlim hdt hrt hr0 hr1
  have hs : ∀ l, δ + ρ * ((l - δ) / ρ) = l := fun l => by field_simp; ring
  have hs0 : ∀ l, l ≤ δ ↔ (l - δ) / ρ ≤ 0 := fun l => by
    rw [div_le_iff₀ hr, zero_mul, sub_nonpos]
  have hsH : ∀ l, H - δ ≤ l ↔ H ≤ (l - δ) / ρ := fun l => by
    rw [le_div_iff₀ hr]
    constructor <;> intro h <;> linarith
  have hD0 : ∀ l, l ≤ δ ∨ H - δ ≤ l → ρ * D ((l - δ) / ρ) = 0 := fun l hl => by
    rw [h0 _ (Or.imp (hs0 l).1 (hsH l).1 hl), mul_zero]
  have hderiv : ∀ l, deriv (fun l => ρ * D ((l - δ) / ρ)) l = deriv D ((l - δ) / ρ) := by
    intro l
    rw [deriv_const_mul_field, deriv_comp_sub_const (f := fun x => D (x / ρ))]
    have h1 : (fun x => D (x / ρ)) = fun x => D (ρ⁻¹ * x) := by ext x; rw [div_eq_inv_mul]
    rw [h1, deriv_comp_mul_left (c := ρ⁻¹) (f := D), smul_eq_mul, div_eq_inv_mul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  have hdz : ∀ x, x < 0 ∨ H < x → deriv D x = 0 := by
    intro x hx
    have h1 : D =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [((isOpen_gt' (0 : ℝ)).union (isOpen_lt' H)).mem_nhds hx] with y hy
      exact h0 y (Or.imp le_of_lt le_of_lt hy)
    rw [h1.deriv_eq, deriv_const]
  classical
  let j₁ : ℝ → ℝ := fun l => if (l - δ) / ρ ∈ Icc 0 H then j ((l - δ) / ρ) else 1
  have hj₁ : ∀ l, (l < δ ∨ H - δ < l) → j₁ l = 1 := by
    intro l hl
    refine ite_eq_right fun h => ?_
    rcases hl with hl | hl
    · linarith [mul_nonneg hr.le h.1, hs l]
    · linarith [mul_le_mul_of_nonneg_left h.2 hr.le, hs l]
  refine ⟨δ, fun l => ρ * D ((l - δ) / ρ), j₁, hd0, hd2, ?_, hD0, ?_, ?_, ?_, hj₁, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hD.dist_le_mul ((x - δ) / ρ) ((y - δ) / ρ)
    rw [Real.dist_eq] at h1 ⊢
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    have h2 : dist ((x - δ) / ρ) ((y - δ) / ρ) = dist x y / ρ := by
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hr]
    rw [h2] at h1
    calc ρ * |D ((x - δ) / ρ) - D ((y - δ) / ρ)| ≤ ρ * (K * (dist x y / ρ)) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = K * dist x y := by field_simp
  · intro l
    beta_reduce
    by_cases hl : l ≤ δ ∨ H - δ ≤ l
    · rw [hD0 l hl, add_zero]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · push Not at hl
      have h1 : (l - δ) / ρ ∈ Icc 0 H :=
        ⟨div_nonneg (by linarith) hr.le, by rw [div_le_iff₀ hr]; linarith⟩
      have h2 := hmaps _ h1
      have h3 : l + ρ * D ((l - δ) / ρ) = δ + ρ * ((l - δ) / ρ + D ((l - δ) / ρ)) := by
        rw [mul_add, ← add_assoc, hs]
      rw [h3]
      refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
      · linarith [mul_nonneg hr.le h2.1]
      · rw [← hdH]
        linarith [mul_le_mul_of_nonneg_left h2.2 hr.le]
  · have h1 : Measurable fun l : ℝ => (l - δ) / ρ := by fun_prop
    exact Measurable.ite (h1 measurableSet_Icc) (hj.comp h1) measurable_const
  · intro l
    simp only [j₁]
    split_ifs
    · exact hjm _
    · exact ⟨hm1, hM⟩
  · -- the substitution `l = δ + ρ x`
    let Φ : ℝ → ℝ := (Icc 0 H).indicator fun x => G (δ + ρ * x, δ + ρ * (x + D x), j x)
      + κ * (1 + deriv D x) ^ 2 / j x
    have e1 : (Icc 0 H).indicator (fun l => G (l, l + ρ * D ((l - δ) / ρ), j₁ l)
        + κ * (1 + deriv (fun l => ρ * D ((l - δ) / ρ)) l) ^ 2 / j₁ l) = fun l => Φ ((l - δ) / ρ) := by
      ext l
      by_cases h1 : (l - δ) / ρ ∈ Icc 0 H
      · have h2 : l ∈ Icc 0 H := by
          have h3 := hs l
          have h4 := mul_nonneg hr.le h1.1
          have h5 := mul_le_mul_of_nonneg_left h1.2 hr.le
          constructor <;> linarith
        have h6 : j₁ l = j ((l - δ) / ρ) := ite_eq_left h1
        rw [indicator_of_mem h2, hderiv, h6]
        simp only [Φ]
        rw [indicator_of_mem h1, mul_add, ← add_assoc, hs]
      · simp only [Φ]
        rw [indicator_of_notMem h1]
        by_cases h2 : l ∈ Icc 0 H
        · have h3 : (l - δ) / ρ < 0 ∨ H < (l - δ) / ρ := by
            by_contra hcon
            push Not at hcon
            exact h1 hcon
          have h4 : j₁ l = 1 := ite_eq_right h1
          rw [indicator_of_mem h2, hderiv, h4, hdz _ h3, h0 _ (Or.imp le_of_lt le_of_lt h3)]
          have := hG1 l h2
          simp only [mul_zero, add_zero, one_pow, mul_one, div_one]
          exact this
        · rw [indicator_of_notMem h2]
    rw [← integral_indicator measurableSet_Icc, e1, integral_sub_right_eq_self (fun x => Φ (x / ρ)) δ,
      Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul]
    refine mul_neg_of_pos_of_neg hr ?_
    simp only [Φ]
    rw [integral_indicator measurableSet_Icc]
    exact hn

/-- **The smooth profile.** A Lipschitz profile of negative energy can be replaced by a smooth one that is the identity near
the plates. -/
theorem exists_smooth_profile {H κ m M : ℝ} (hH : 0 < H) (hm : 0 < m) (hm1 : m ≤ 1) (hM : 1 ≤ M) {G : ℝ × ℝ × ℝ → ℝ}
    (hG : Continuous G) (hG1 : ∀ l ∈ Icc 0 H, G (l, l, 1) + κ = 0) {D j : ℝ → ℝ} {K : ℝ≥0} (hD : LipschitzWith K D)
    (h0 : ∀ l, l ≤ 0 ∨ H ≤ l → D l = 0) (hmaps : ∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H) (hj : Measurable j)
    (hjm : ∀ l, j l ∈ Icc m M)
    (hneg : ∫ l in Icc 0 H, (G (l, l + D l, j l) + κ * (1 + deriv D l) ^ 2 / j l) < 0) :
    ∃ (δ : ℝ) (D₁ J : ℝ → ℝ), 0 < δ ∧ δ < H / 2 ∧ ContDiff ℝ ∞ D₁ ∧ ContDiff ℝ ∞ J ∧ (∀ l, J l ∈ Icc m M) ∧
      (∀ l, l ≤ δ ∨ H - δ ≤ l → D₁ l = 0 ∧ J l = 1) ∧ (∀ l ∈ Icc δ (H - δ), l + D₁ l ∈ Icc δ (H - δ)) ∧
      ∫ l in Icc 0 H, (G (l, l + D₁ l, J l) + κ * (1 + deriv D₁ l) ^ 2 / J l) < 0 := by
  obtain ⟨d, D₂, j₂, hd, hdH, hD₂, h2, h3, hj₂, hjm₂, h4, h5⟩ :=
    exists_compressed hH hm hm1 hM hG hG1 hD h0 hmaps hj hjm hneg
  obtain ⟨g, g1, -, g2, g3, g4, g5⟩ := exists_smooth_lipschitz (L := 0) hD₂ (by simp)
  obtain ⟨k, k1, -, k2, k3, k4⟩ := exists_smooth_bounded (L := 0) hj₂ hjm₂ (by simp)
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 + (K : ℝ)) / ((n : ℝ) + 1) < d / 2 := by
    have h6 : Tendsto (fun n : ℕ => (1 + (K : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact h6.eventually (gt_mem_nhds (by positivity))
  have facts : ∀ n : ℕ, (1 + (K : ℝ)) / ((n : ℝ) + 1) < d / 2 →
      (∀ l, l ≤ d / 2 ∨ H - d / 2 ≤ l → g n l = 0 ∧ k n l = 1) ∧
      ∀ l ∈ Icc (d / 2) (H - d / 2), l + g n l ∈ Icc (d / 2) (H - d / 2) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [add_div] at hn
    have e1 : 0 ≤ (K : ℝ) / ((n : ℝ) + 1) := by positivity
    have e2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨fun l hl => ⟨g5 n l fun y hy => h2 y ?_, k4 n l 1 fun y hy => h4 y ?_⟩, fun l hl => ?_⟩
    · have := abs_le.1 hy
      rcases hl with hl | hl
      · left; linarith
      · right; linarith
    · have := abs_le.1 hy
      rcases hl with hl | hl
      · left; linarith
      · right; linarith
    · have h7 := abs_le.1 (g2 n l)
      have h8 := h3 l
      constructor
      · by_cases h9 : l ≤ d - 1 / ((n : ℝ) + 1)
        · rw [g5 n l fun y hy => h2 y (Or.inl (by linarith [(abs_le.1 hy).2])), add_zero]
          exact hl.1
        · have h10 : d - 1 / ((n : ℝ) + 1) ≤ min l d := le_min (not_le.1 h9).le (by linarith)
          linarith [h8.1, h7.1]
      · by_cases h9 : H - d + 1 / ((n : ℝ) + 1) ≤ l
        · rw [g5 n l fun y hy => h2 y (Or.inr (by linarith [(abs_le.1 hy).1])), add_zero]
          exact hl.2
        · have h10 : max l (H - d) ≤ H - d + 1 / ((n : ℝ) + 1) := max_le (not_le.1 h9).le (by linarith)
          linarith [h8.2, h7.2]
  have hlim : Tendsto (fun n => ∫ l in Icc 0 H, (G (l, l + g n l, k n l) + κ * (1 + deriv (g n) l) ^ 2 / k n l)) atTop
      (𝓝 (∫ l in Icc 0 H, (G (l, l + D₂ l, j₂ l) + κ * (1 + deriv D₂ l) ^ 2 / j₂ l))) := by
    refine tendsto_integral_profile (M := M) (V := 1 + K) (u := fun _ l => l)
      (z := fun n l => l + g n l) (v := fun n l => 1 + deriv (g n) l) (j := k)
      (u₀ := fun l => l) (z₀ := fun l => l + D₂ l) (v₀ := fun l => 1 + deriv D₂ l) (j₀ := j₂) hm hG
      (fun n => continuous_id.aestronglyMeasurable)
      (fun n => (continuous_id.add (g1 n).continuous).aestronglyMeasurable)
      (fun n => ((measurable_deriv (g n)).const_add 1).aestronglyMeasurable)
      (fun n => (k1 n).continuous.aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_ fun l _ => (hjm₂ l).1
    · filter_upwards [hsmall] with n hn l hl
      obtain ⟨f1, f2⟩ := facts n hn
      refine ⟨hl, ?_, (abs_add_le _ _).trans (add_le_add (by simp) (g3 n l)), k2 n l⟩
      by_cases h6 : l ≤ d / 2 ∨ H - d / 2 ≤ l
      · rw [(f1 l h6).1, add_zero]
        exact hl
      · push Not at h6
        have := f2 l ⟨h6.1.le, h6.2.le⟩
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · exact Eventually.of_forall fun l => tendsto_const_nhds
    · refine Eventually.of_forall fun l => ?_
      have h6 : Tendsto (fun n : ℕ => (K : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h7 : Tendsto (fun n => g n l) atTop (𝓝 (D₂ l)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun n => g2 n l) h6
      exact h7.const_add l
    · filter_upwards [ae_restrict_of_ae g4] with l hl using hl.const_add 1
    · exact ae_restrict_of_ae k3
  obtain ⟨n, hn1, hn2⟩ := (hsmall.and (hlim.eventually (gt_mem_nhds h5))).exists
  obtain ⟨f1, f2⟩ := facts n hn1
  exact ⟨d / 2, g n, k n, by positivity, by linarith, g1 n, k1 n, k2 n, f1, f2, hn2⟩

end Profile

/-! ## The plane maps -/

section Maps

/-- A function `l + e(l)` with positive derivative that is the identity outside `(a, b)`. -/
theorem stretch_facts {a b H : ℝ} (ha : 0 < a) (hb : b < H) {e : ℝ → ℝ} (he : Differentiable ℝ e)
    (hpos : ∀ l, 0 < 1 + deriv e l) (h0 : ∀ l, l ≤ a ∨ b ≤ l → e l = 0) :
    StrictMono (fun l => l + e l) ∧ Function.Surjective (fun l => l + e l) ∧
      ∀ l, l + e l ∈ Icc 0 H ↔ l ∈ Icc 0 H := by
  have hmono : StrictMono fun l => l + e l := by
    refine strictMono_of_deriv_pos fun l => ?_
    rw [deriv_fun_add differentiableAt_fun_id (he l), deriv_id'']
    exact hpos l
  have hcont : Continuous fun l => l + e l := continuous_id.add he.continuous
  refine ⟨hmono, ?_, fun l => ?_⟩
  · refine hcont.surjective ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop b] with l hl
      simp [h0 l (Or.inr hl)]
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot a] with l hl
      simp [h0 l (Or.inl hl)]
  · have e0 : 0 + e 0 = 0 := by rw [h0 0 (Or.inl ha.le), add_zero]
    have e1 : H + e H = H := by rw [h0 H (Or.inr hb.le), add_zero]
    have i0 := hmono.le_iff_le (a := 0) (b := l)
    have i1 := hmono.le_iff_le (a := l) (b := H)
    simp only [e0, e1] at i0 i1
    exact and_congr i0 i1

/-- The displacement of the stretch over one period: the product of `D` and the tent. -/
theorem exists_stretch {a a' b' b : ℝ} (ha : a < a') (hb : b' < b) (hab : a' ≤ b') {D : ℝ → ℝ}
    (hD : ContDiff ℝ ∞ D) (h0 : ∀ l, l ≤ a' ∨ b' ≤ l → D l = 0) (hDm : ∀ l ∈ Icc a' b', l + D l ∈ Icc a' b') :
    ∃ E : ℝ × ℝ → ℝ, ContDiff ℝ ∞ E ∧ (∀ m l, m ≤ a' ∨ b' ≤ m → E (m, l) = 0) ∧
      (∀ m l, l ≤ a ∨ b ≤ l → E (m, l) = 0) ∧ (∀ l, E (l, l) = D l) ∧
      ∃ μ > 0, ∀ m l, ∀ c ∈ Icc (0 : ℝ) 1, μ ≤ 1 + c * deriv (fun l => E (m, l)) l := by
  obtain ⟨β, ⟨r, hr, hβ⟩, h1, h2, h3, h4⟩ := exists_tent ha hb hab
  have hE0 : ∀ m l, m ≤ a' ∨ b' ≤ m → D m * β m l = 0 := fun m l hm => by rw [h0 m hm, zero_mul]
  have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 * β p.1 p.2 := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨m, l⟩
    by_cases hm : m ∈ Ioo (a' - r) (b' + r)
    · exact (hD.comp contDiff_fst).contDiffAt.mul
        (hβ.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hm, mem_univ _⟩))
    · have hm' : m < a' ∨ b' < m := by
        by_contra hcon
        push Not at hcon
        exact hm ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      have h5 : (fun p : ℝ × ℝ => D p.1 * β p.1 p.2) =ᶠ[𝓝 (m, l)] fun _ => 0 := by
        have h6 : {m : ℝ | m < a' ∨ b' < m} ∈ 𝓝 m :=
          ((isOpen_gt' a').union (isOpen_lt' b')).mem_nhds hm'
        filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds h6] with p hp
        exact hE0 _ _ (Or.imp le_of_lt le_of_lt hp)
      exact contDiffAt_const.congr_of_eventuallyEq h5
  have hEl : ∀ m l, l ≤ a ∨ b ≤ l → D m * β m l = 0 := by
    intro m l hl
    by_cases hm : m ∈ Icc a' b'
    · rw [h2 m hm l hl, mul_zero]
    · refine hE0 m l ?_
      by_contra hcon
      push Not at hcon
      exact hm ⟨hcon.1.le, hcon.2.le⟩
  have hd : ∀ m l, deriv (fun l => D m * β m l) l = D m * deriv (β m) l := fun m l => by
    rw [deriv_const_mul_field]
  have hpos : ∀ m l, ∀ c ∈ Icc (0 : ℝ) 1, 0 < 1 + c * (D m * deriv (β m) l) := by
    intro m l c hc
    by_cases hm : m ∈ Icc a' b'
    · have := h4 m hm (D m) (hDm m hm).1 (hDm m hm).2 c hc l
      rwa [mul_assoc] at this
    · have : D m = 0 := by
        refine h0 m ?_
        by_contra hcon
        push Not at hcon
        exact hm ⟨hcon.1.le, hcon.2.le⟩
      simp [this]
  refine ⟨fun p => D p.1 * β p.1 p.2, hE, hE0, hEl, fun l => ?_, ?_⟩
  · by_cases hl : l ∈ Icc a' b'
    · simp [h1 l hl]
    · have : D l = 0 := by
        refine h0 l ?_
        by_contra hcon
        push Not at hcon
        exact hl ⟨hcon.1.le, hcon.2.le⟩
      simp [this]
  · have hcd : Continuous fun q : ℝ × ℝ × ℝ => 1 + q.1 * deriv (fun l => D q.2.1 * β q.2.1 l) q.2.2 := by
      have h7 : ∀ m l, deriv (fun l => D m * β m l) l =
          fderiv ℝ (fun p : ℝ × ℝ => D p.1 * β p.1 p.2) (m, l) (0, 1) := by
        intro m l
        have h8 : HasDerivAt (fun l : ℝ => (m, l)) ((0 : ℝ), (1 : ℝ)) l :=
          (hasDerivAt_const l m).prodMk (hasDerivAt_id l)
        exact (((hE.differentiable (by simp)) (m, l)).hasFDerivAt.comp_hasDerivAt l h8).deriv
      simp only [h7]
      have h9 : Continuous (fderiv ℝ fun p : ℝ × ℝ => D p.1 * β p.1 p.2) := hE.continuous_fderiv (by simp)
      fun_prop
    obtain ⟨q₀, hq₀, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := a') (b := b')).prod (isCompact_Icc (a := a) (b := b)))).exists_isMinOn
      ⟨(0, a', a), ⟨by simp, ⟨le_refl _, hab⟩, ⟨le_refl _, by linarith⟩⟩⟩ hcd.continuousOn
    have hq₀pos := hpos q₀.2.1 q₀.2.2 q₀.1 hq₀.1
    rw [← hd] at hq₀pos
    refine ⟨min (1 + q₀.1 * deriv (fun l => D q₀.2.1 * β q₀.2.1 l) q₀.2.2) 1, lt_min hq₀pos one_pos, ?_⟩
    intro m l c hc
    by_cases hm : m ∈ Icc a' b'
    · by_cases hl : l ∈ Icc a b
      · exact (min_le_left _ _).trans (hmin (a := (c, m, l)) ⟨hc, hm, hl⟩)
      · refine (min_le_right _ _).trans ?_
        have hl' : l < a ∨ b < l := by
          by_contra hcon
          push Not at hcon
          exact hl ⟨hcon.1, hcon.2⟩
        have h5 : (fun l => D m * β m l) =ᶠ[𝓝 l] fun _ => 0 := by
          filter_upwards [((isOpen_gt' a).union (isOpen_lt' b)).mem_nhds hl'] with x hx
          exact hEl m x (Or.imp le_of_lt le_of_lt hx)
        have h6 : deriv (fun l => D m * β m l) l = 0 := by rw [h5.deriv_eq, deriv_const]
        simp only [h6, mul_zero, add_zero, le_refl]
    · refine (min_le_right _ _).trans ?_
      have : D m = 0 := by
        refine h0 m ?_
        by_contra hcon
        push Not at hcon
        exact hm ⟨hcon.1.le, hcon.2.le⟩
      simp [this]

/-- The map of the plane: a shear, a stretch of the second coordinate at a fixed value of `t = (q - q₀)/ε + l`, and the shear
back. -/
noncomputable def shearMap (E : ℝ × ℝ → ℝ) (ε q₀ c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 - ε * (c * E ((u.1 - q₀) / ε + u.2, u.2)), u.2 + c * E ((u.1 - q₀) / ε + u.2, u.2))

/-- The determinant of the map of the plane. -/
theorem det_shearMap {E : ℝ × ℝ → ℝ} (hE : Differentiable ℝ E) {ε : ℝ} (hε : 0 < ε) (q₀ c : ℝ) (u : ℝ × ℝ) :
    (fderiv ℝ (shearMap E ε q₀ c) u).det = 1 + c * deriv (fun l => E ((u.1 - q₀) / ε + u.2, l)) u.2 := by
  let F := fderiv ℝ E ((u.1 - q₀) / ε + u.2, u.2)
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => ((v.1 - q₀) / ε + v.2, v.2))
      ((ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) u := by
    refine HasFDerivAt.prodMk (HasFDerivAt.add ?_ hasFDerivAt_snd) hasFDerivAt_snd
    have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).sub_const q₀).const_smul ε⁻¹
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp [div_eq_inv_mul]
  have h2 := ((hE _).hasFDerivAt.comp u h1).const_mul c
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).sub (h2.const_mul ε)
  have h4 := (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).add h2
  have h5 : HasFDerivAt (shearMap E ε q₀ c) _ u := h3.prodMk h4
  have h6 : deriv (fun l => E ((u.1 - q₀) / ε + u.2, l)) u.2 = F (0, 1) := by
    have h8 : HasDerivAt (fun l : ℝ => ((u.1 - q₀) / ε + u.2, l)) ((0 : ℝ), (1 : ℝ)) u.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hE _).hasFDerivAt.comp_hasDerivAt u.2 h8).deriv
  have e1 : F (ε⁻¹, 0) = ε⁻¹ * F (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]; simp
  have e2 : F (1, 1) = F (1, 0) + F (0, 1) := by
    rw [← map_add]; simp
  rw [h5.fderiv, det_plane, h6]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  change (1 - ε * (c * F (ε⁻¹, 0))) * (1 + c * F (1, 1)) - (0 - ε * (c * F (1, 1))) * (c * F (ε⁻¹, 0)) = _
  rw [e1, e2]
  field_simp
  ring

/-- **The maps.** For a smooth profile there is a family of plane maps that takes the line `q = q₀` to the profile, up to a
small displacement across the field. -/
theorem exists_family {L₀ H ε q₀ a a' b' b M : ℝ} (h₀ : 0 < L₀) (hε : 0 < ε) (hp : H < L₀ / ε) (ha : 0 < a) (haa : a < a')
    (hab : a' ≤ b') (hbb : b' < b) (hb : b < H) {D J : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (hJ : ContDiff ℝ ∞ J)
    (hJ0 : ∀ l, 0 < J l) (hJM : ∀ l, J l ≤ M) (h0 : ∀ l, l ≤ a' ∨ b' ≤ l → D l = 0 ∧ J l = 1)
    (hDm : ∀ l ∈ Icc a' b', l + D l ∈ Icc a' b') :
    ∃ Ψ : ℝ → ℝ × ℝ → ℝ × ℝ, IsPlaneFamily true L₀ H Ψ J ∧
      (∀ l ∈ Icc 0 H, Ψ 1 (q₀, l) = (q₀ - ε * D l, l + D l)) ∧
      ∀ l ∈ Ioo 0 H, fderiv ℝ (Ψ 1) (q₀, l) (0, 1) = (-(ε * deriv D l), 1 + deriv D l) := by
  obtain ⟨E₀, hE₀, h1, h2, h3, μ, hμ, h4⟩ := exists_stretch haa hbb hab hD (fun l hl => (h0 l hl).1) hDm
  let p := L₀ / ε
  have hp0 : 0 < p := div_pos h₀ hε
  let E : ℝ × ℝ → ℝ := fun q => E₀ (p * Int.fract (q.1 / p), q.2)
  have hE : ContDiff ℝ ∞ E := contDiff_fract hE₀ (ha.trans haa) ((hbb.trans hb).trans hp) hp0 h1
  have hEd : Differentiable ℝ E := hE.differentiable (by simp)
  have hE2 : ∀ t l, l ≤ a ∨ b ≤ l → E (t, l) = 0 := fun t l hl => h2 _ l hl
  have hEμ : ∀ t l, ∀ c ∈ Icc (0 : ℝ) 1, μ ≤ 1 + c * deriv (fun l => E (t, l)) l := fun t l c hc => h4 (p * Int.fract (t / p)) l c hc
  have hEp : ∀ t l, E (t + p, l) = E (t, l) := fun t l => by
    simp only [E]
    rw [add_div, div_self hp0.ne', Int.fract_add_one]
  have hstretch : ∀ c ∈ Icc (0 : ℝ) 1, ∀ t, StrictMono (fun l => l + c * E (t, l)) ∧
      Function.Surjective (fun l => l + c * E (t, l)) ∧ ∀ l, l + c * E (t, l) ∈ Icc 0 H ↔ l ∈ Icc 0 H := by
    intro c hc t
    have hd : Differentiable ℝ fun l => E (t, l) := hEd.comp (by fun_prop)
    refine stretch_facts (e := fun l => c * E (t, l)) ha hb (hd.const_mul c) (fun l => ?_) fun l hl => ?_
    · rw [deriv_const_mul_field]
      exact hμ.trans_le (hEμ t l c hc)
    · simp only [hE2 t l hl, mul_zero]
  have hdet : ∀ c u, (fderiv ℝ (shearMap E ε q₀ c) u).det
      = 1 + c * deriv (fun l => E ((u.1 - q₀) / ε + u.2, l)) u.2 := det_shearMap hEd hε q₀
  have ht : ∀ c (u : ℝ × ℝ), ((shearMap E ε q₀ c u).1 - q₀) / ε + (shearMap E ε q₀ c u).2 = (u.1 - q₀) / ε + u.2 := by
    intro c u
    simp only [shearMap]
    field_simp
    ring
  have hline : ∀ l ∈ Icc 0 H, shearMap E ε q₀ 1 (q₀, l) = (q₀ - ε * D l, l + D l) := by
    intro l hl
    have h5 : Int.fract (l / p) = l / p :=
      Int.fract_eq_self.2 ⟨div_nonneg hl.1 hp0.le, (div_lt_one hp0).2 (hl.2.trans_lt hp)⟩
    have h6 : E (l, l) = D l := by
      simp only [E]
      rw [h5, mul_div_cancel₀ l hp0.ne', h3]
    simp [shearMap, h6]
  refine ⟨shearMap E ε q₀, ⟨⟨?_, fun c hc => ⟨?_, ?_⟩, fun c hc u => ?_, fun u => ?_, hJ, hJ0⟩, fun c hc u => ?_,
    fun c hc u => ?_, fun h => by simp at h, ⟨(1 + M) / μ, fun c hc u => ?_⟩, fun _ => ⟨min a (H - b), ?_, ?_⟩⟩, hline, ?_⟩
  · have h5 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => E ((p.2.1 - q₀) / ε + p.2.2, p.2.2) := hE.comp (by fun_prop)
    unfold shearMap
    exact ((contDiff_fst.comp contDiff_snd).sub (contDiff_const.mul (contDiff_fst.mul h5))).prodMk
      ((contDiff_snd.comp contDiff_snd).add (contDiff_fst.mul h5))
  · intro u v huv
    have h5 : (u.1 - q₀) / ε + u.2 = (v.1 - q₀) / ε + v.2 := by rw [← ht c u, ← ht c v, huv]
    have h6 := congrArg Prod.snd huv
    simp only [shearMap] at h6
    rw [← h5] at h6
    have h7 := (hstretch c hc ((u.1 - q₀) / ε + u.2)).1.injective h6
    refine Prod.ext ?_ h7
    rw [h7, add_left_inj, div_left_inj' hε.ne', sub_left_inj] at h5
    exact h5
  · intro v
    obtain ⟨l, hl⟩ := (hstretch c hc ((v.1 - q₀) / ε + v.2)).2.1 v.2
    simp only at hl
    refine ⟨(q₀ + ε * ((v.1 - q₀) / ε + v.2 - l), l), ?_⟩
    have h5 : (q₀ + ε * ((v.1 - q₀) / ε + v.2 - l) - q₀) / ε + l = (v.1 - q₀) / ε + v.2 := by field_simp; ring
    refine Prod.ext ?_ ?_
    · simp only [shearMap]
      rw [h5]
      have h6 : c * E ((v.1 - q₀) / ε + v.2, l) = v.2 - l := by linarith
      rw [h6]
      field_simp
      ring
    · simp only [shearMap]
      rw [h5]
      exact hl
  · rw [hdet]
    exact hμ.trans_le (hEμ _ _ c hc)
  · simp [shearMap]
  · exact (hstretch c hc ((u.1 - q₀) / ε + u.2)).2.2 u.2
  · have h5 : (u.1 + L₀ - q₀) / ε + u.2 = (u.1 - q₀) / ε + u.2 + p := by simp only [p]; ring
    refine Prod.ext ?_ ?_
    · simp only [shearMap, planePeriod, ite_true, Prod.fst_add, Prod.snd_add, add_zero]
      rw [h5, hEp]
      ring
    · simp only [shearMap, planePeriod, ite_true, Prod.fst_add, Prod.snd_add, add_zero]
      rw [h5, hEp]
  · rw [hdet]
    have h5 := hEμ ((u.1 - q₀) / ε + u.2) u.2 c hc
    have h6 : 0 < 1 + M := by linarith [hJ0 0, hJM 0]
    have h7 : c * (J u.2 - 1) ≤ M := by nlinarith [hc.1, hc.2, hJ0 u.2, hJM u.2]
    calc 1 + c * (J u.2 - 1) ≤ 1 + M := by linarith
      _ = (1 + M) / μ * μ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_pos h6 hμ).le
  · exact lt_min ha (sub_pos.2 hb)
  · intro c _ u hu
    have h5 : u.2 ≤ a ∨ b ≤ u.2 :=
      Or.imp (fun h => h.trans (min_le_left _ _)) (fun h => by linarith [min_le_right a (H - b)]) hu
    refine ⟨?_, (h0 u.2 (Or.imp (fun h => h.trans haa.le) (fun h => hbb.le.trans h) h5)).2⟩
    simp [shearMap, hE2 _ _ h5]
  · intro l hl
    have h5 : HasDerivAt (fun s : ℝ => (q₀, s)) ((0 : ℝ), (1 : ℝ)) l := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h6 : DifferentiableAt ℝ (shearMap E ε q₀ 1) (q₀, l) := by
      have h7 : DifferentiableAt ℝ (fun u : ℝ × ℝ => E ((u.1 - q₀) / ε + u.2, u.2)) (q₀, l) :=
        (hEd _).comp _ (by fun_prop)
      unfold shearMap
      exact (differentiableAt_fst.sub ((h7.const_mul _).const_mul _)).prodMk
        (differentiableAt_snd.add (h7.const_mul _))
    have h7 := h6.hasFDerivAt.comp_hasDerivAt l h5
    have h8 : (shearMap E ε q₀ 1 ∘ fun s : ℝ => (q₀, s)) =ᶠ[𝓝 l] fun s => (q₀ - ε * D s, s + D s) := by
      filter_upwards [Ioo_mem_nhds hl.1 hl.2] with s hs using hline s ⟨hs.1.le, hs.2.le⟩
    have h9 : HasDerivAt D (deriv D l) l := (hD.differentiable (by simp) l).hasDerivAt
    have h10 : HasDerivAt (fun s => (q₀ - ε * D s, s + D s)) (-(ε * deriv D l), 1 + deriv D l) l :=
      ((h9.const_mul ε).const_sub q₀).prodMk ((hasDerivAt_id l).add h9)
    exact (h7.congr_of_eventuallyEq h8.symm).unique h10

end Maps

/-! ## The field line and its profile -/

section Line

variable {P : Plasma} {L₀ L₁ H : ℝ}

/-- The point of the vertical line over `(q₀, y₀)` at the height `l`. -/
@[expose] noncomputable def linePoint (q₀ y₀ l : ℝ) : Space := place true y₀ ((q₀, l), 0)

theorem linePoint_zero (q₀ y₀ l : ℝ) : linePoint q₀ y₀ l 0 = q₀ := rfl

theorem linePoint_one (q₀ y₀ l : ℝ) : linePoint q₀ y₀ l 1 = y₀ := add_zero y₀

theorem linePoint_two (q₀ y₀ l : ℝ) : linePoint q₀ y₀ l 2 = l := rfl

theorem linePoint_eq (q₀ y₀ l : ℝ) : linePoint q₀ y₀ l = linePoint q₀ y₀ 0 + l • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i
  · simp [linePoint_zero]
  · simp [linePoint_one]
  · simp [linePoint_two]

theorem hasDerivAt_linePoint (q₀ y₀ l : ℝ) : HasDerivAt (linePoint q₀ y₀) (EuclideanSpace.single 2 1) l := by
  have h1 := ((hasDerivAt_id l).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (linePoint q₀ y₀ 0)
  rw [one_smul] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => linePoint_eq q₀ y₀ s)

theorem continuous_linePoint (q₀ y₀ : ℝ) : Continuous (linePoint q₀ y₀) :=
  continuous_iff_continuousAt.2 fun l => (hasDerivAt_linePoint q₀ y₀ l).continuousAt

theorem mem_carrier (hF : P.IsVertical L₀ L₁ H) {a : Space} : a ∈ P.region.carrier ↔ a 2 ∈ Icc 0 H := by
  rw [hF.region_eq]; exact Iff.rfl

theorem mem_held (hF : P.IsVertical L₀ L₁ H) {a : Space} : a ∈ P.region.held ↔ a 2 = 0 ∨ a 2 = H := by
  rw [hF.region_eq]; exact Iff.rfl

/-- The field is free of divergence, so its strength does not change along the line. -/
theorem fderiv_field_two (hP : P.IsEquilibrium) (hF : P.IsVertical L₀ L₁ H) {a : Space} (ha : a ∈ P.region.carrier) :
    fderiv ℝ P.field a (EuclideanSpace.single 2 1) 2 = 0 := by
  have hd : DifferentiableAt ℝ P.field a := hP.smooth_field.differentiableAt ha
  have h1 : ∀ i : Fin 3, i ≠ 2 → fderiv ℝ P.field a (EuclideanSpace.single i 1) i = 0 := by
    intro i hi
    have h2 : HasDerivAt (fun s : ℝ => a + s • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add a
    have h3 : HasFDerivAt P.field (fderiv ℝ P.field a) (a + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using hd.hasFDerivAt
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h3.comp_hasDerivAt (0 : ℝ) h2)
    have h5 : ∀ s : ℝ, P.field (a + s • EuclideanSpace.single i (1 : ℝ)) i = 0 := by
      intro s
      have h6 : a + s • EuclideanSpace.single i (1 : ℝ) ∈ P.region.carrier := by
        rw [mem_carrier hF] at ha ⊢
        have : (EuclideanSpace.single i (1 : ℝ) : Space) 2 = 0 := by simp [hi.symm]
        rw [PiLp.add_apply, PiLp.smul_apply, this, smul_zero, add_zero]
        exact ha
      obtain ⟨e0, e1, -⟩ := hF.field_eq _ h6
      fin_cases i
      · exact e0
      · exact e1
      · exact absurd rfl hi
    exact h4.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h5))
  have h7 := hP.divergence_free a ha
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three] at h7
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    ContinuousLinearMap.coe_coe] at h7
  rw [h1 0 (by decide), h1 1 (by decide), zero_add, zero_add] at h7
  exact h7

theorem field_linePoint (hP : P.IsEquilibrium) (hF : P.IsVertical L₀ L₁ H) (q₀ y₀ : ℝ) :
    ∀ l ∈ Icc 0 H, P.field (linePoint q₀ y₀ l) 2 = P.field (linePoint q₀ y₀ 0) 2 := by
  have hmem : ∀ l ∈ Icc 0 H, linePoint q₀ y₀ l ∈ P.region.carrier := fun l hl => (mem_carrier hF).2 hl
  have h1 : ∀ l ∈ Icc 0 H, HasDerivAt (fun l => P.field (linePoint q₀ y₀ l) 2) 0 l := by
    intro l hl
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt l
      ((hP.smooth_field.differentiableAt (hmem l hl)).hasFDerivAt.comp_hasDerivAt l (hasDerivAt_linePoint q₀ y₀ l))
    have h3 := fderiv_field_two hP hF (hmem l hl)
    exact h3 ▸ h2
  exact constant_of_has_deriv_right_zero (fun l hl => (h1 l hl).continuousAt.continuousWithinAt)
    fun l hl => (h1 l ⟨hl.1, hl.2.le⟩).hasDerivWithinAt

/-- A field line is a vertical segment from plate to plate that is run through with constant speed. -/
theorem line_eq (hP : P.IsEquilibrium) (hF : P.IsVertical L₀ L₁ H) {c : ℝ → Space} {T : ℝ} (hc : P.IsLine c T) :
    ∃ b₀ > 0, b₀ * T = H ∧ (∀ l ∈ Icc 0 H, P.field (linePoint (c 0 0) (c 0 1) l) 2 = b₀) ∧
      ∀ t ∈ Icc 0 T, c t = linePoint (c 0 0) (c 0 1) (b₀ * t) := by
  have hT := hc.pos
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl _, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_refl _⟩
  have hcoord : ∀ (i : Fin 3), ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => c t i) (P.field (c t) i) (Icc 0 T) t := by
    intro i t ht
    exact (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hc.hasDerivWithinAt t ht)
  have hconst : ∀ f : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) → ∀ t ∈ Icc 0 T, f t = f 0 := by
    intro f hf
    refine constant_of_has_deriv_right_zero (fun t ht => (hf t ht).continuousWithinAt) fun t ht => ?_
    exact (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have h0 : ∀ t ∈ Icc 0 T, c t 0 = c 0 0 := hconst _ fun t ht => by
    have := hcoord 0 t ht
    rwa [(hF.field_eq _ (hc.mem t ht)).1] at this
  have h1 : ∀ t ∈ Icc 0 T, c t 1 = c 0 1 := hconst _ fun t ht => by
    have := hcoord 1 t ht
    rwa [(hF.field_eq _ (hc.mem t ht)).2.1] at this
  have h2 : ∀ t ∈ Icc 0 T, c t = linePoint (c 0 0) (c 0 1) (c t 2) := by
    intro t ht
    ext i
    fin_cases i
    · exact h0 t ht
    · exact (h1 t ht).trans (linePoint_one _ _ _).symm
    · rfl
  have hheight : ∀ t ∈ Icc 0 T, c t 2 ∈ Icc 0 H := fun t ht => (mem_carrier hF).1 (hc.mem t ht)
  have hb := field_linePoint hP hF (c 0 0) (c 0 1)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = P.field (linePoint (c 0 0) (c 0 1) 0) 2 := ⟨_, rfl⟩
  rw [← hb₀] at hb
  have hbt : ∀ t ∈ Icc 0 T, P.field (c t) 2 = b₀ := fun t ht => by
    rw [h2 t ht]
    exact hb _ (hheight t ht)
  have hpos : 0 < b₀ := by
    rw [← hbt 0 h0T]
    exact (hF.field_eq _ (hc.mem 0 h0T)).2.2
  have h3 : ∀ t ∈ Icc 0 T, c t 2 - b₀ * t = c 0 2 - b₀ * 0 := hconst (fun t => c t 2 - b₀ * t) fun t ht => by
    have h4 := (hcoord 2 t ht).sub (((hasDerivAt_id t).const_mul b₀).hasDerivWithinAt (s := Icc 0 T))
    rw [hbt t ht, mul_one, sub_self] at h4
    exact h4
  have h5 := h3 T hTT
  have h6 : 0 < b₀ * T := mul_pos hpos hT
  have h7 := hheight 0 h0T
  have h8 := hheight T hTT
  have h9 : c 0 2 = 0 ∧ c T 2 = H := by
    rcases hc.ends with ⟨e0, e1⟩ | ⟨-, e1, -⟩
    · rw [mem_held hF] at e0 e1
      rcases e0 with e0 | e0
      · refine ⟨e0, ?_⟩
        rcases e1 with e1 | e1
        · linarith
        · exact e1
      · linarith [h8.2]
    · rw [hF.region_eq, mem_layer_periods] at e1
      obtain ⟨m, n, e1⟩ := e1
      have e2 : c T 2 - c 0 2 = 0 := by
        have := congrArg (fun a : Space => a 2) e1
        simpa using this
      linarith
  refine ⟨b₀, hpos, by linarith [h9.1, h9.2], hb, fun t ht => ?_⟩
  have h10 := h3 t ht
  have h11 : c t 2 = b₀ * t := by linarith [h9.1]
  rw [h2 t ht, h11]

/-- The function `w` splits into a part without the velocity and the energy of the field. -/
theorem w_eq (a x v : Space) (J : ℝ) : P.w a x v J = P.w a x 0 J + ‖v‖ ^ 2 / 2 / J := by
  simp only [Plasma.w, norm_zero]
  ring

/-- The function `w` depends on the new place through its height only. -/
theorem w_height (hF : P.IsVertical L₀ L₁ H) (a v : Space) (J : ℝ) {x x' : Space} (hx : x ∈ P.region.carrier)
    (hx' : x' ∈ P.region.carrier) (h : x 2 = x' 2) : P.w a x v J = P.w a x' v J := by
  simp only [Plasma.w, hF.totalPressure x hx x' hx' h, hF.potential x hx x' hx' h]

/-- The part of `w` without the velocity on the line over `(q₀, y₀)`, as a function of the old height, the new height and the
change of volume. It is continued by constants beyond `[0, H]` and `[m, M]`. -/
noncomputable def lineG (P : Plasma) (H m M q₀ y₀ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  P.w (linePoint q₀ y₀ (max 0 (min H p.1))) (linePoint q₀ y₀ (max 0 (min H p.2.1))) 0 (max m (min M p.2.2))

theorem clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : max a (min b x) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_eq {a b x : ℝ} (h : x ∈ Icc a b) : max a (min b x) = x := by
  rw [min_eq_right h.2, max_eq_right h.1]

theorem lineG_eq {m M q₀ y₀ l z j : ℝ} (hl : l ∈ Icc 0 H) (hz : z ∈ Icc 0 H) (hj : j ∈ Icc m M) :
    lineG P H m M q₀ y₀ (l, z, j) = P.w (linePoint q₀ y₀ l) (linePoint q₀ y₀ z) 0 j := by
  simp only [lineG, clamp_eq hl, clamp_eq hz, clamp_eq hj]

theorem continuous_lineG (hH : 0 ≤ H) (hP : P.IsEquilibrium) (hF : P.IsVertical L₀ L₁ H) {m M : ℝ} (hm : 0 < m)
    (q₀ y₀ : ℝ) : Continuous (lineG P H m M q₀ y₀) := by
  have hcl : ∀ x, linePoint q₀ y₀ (max 0 (min H x)) ∈ P.region.carrier := fun x =>
    (mem_carrier hF).2 (clamp_mem hH x)
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => linePoint q₀ y₀ (max 0 (min H p.1)) :=
    (continuous_linePoint q₀ y₀).comp (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => linePoint q₀ y₀ (max 0 (min H p.2.1)) :=
    (continuous_linePoint q₀ y₀).comp (by fun_prop)
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => max m (min M p.2.2) := by fun_prop
  have hρ := hP.smooth_density.continuousOn.comp_continuous h1 fun p => hcl p.1
  have hs := hP.smooth_entropy.continuousOn.comp_continuous h1 fun p => hcl p.1
  have hΦ := hP.smooth_potential.continuousOn.comp_continuous h1 fun p => hcl p.1
  have hΦ' := hP.smooth_potential.continuousOn.comp_continuous h2 fun p => hcl p.2.1
  have hB := hP.smooth_field.continuousOn.comp_continuous h1 fun p => hcl p.1
  have hQ := hP.continuousOn_totalPressure.comp_continuous h1 fun p => hcl p.1
  have hQ' := hP.continuousOn_totalPressure.comp_continuous h2 fun p => hcl p.2.1
  have hρ0 : ∀ p : ℝ × ℝ × ℝ, 0 < P.density (linePoint q₀ y₀ (max 0 (min H p.1))) := fun p =>
    hP.density_pos _ (hcl p.1)
  have he : ∀ f : ℝ × ℝ × ℝ → ℝ, Continuous f → (∀ p, 0 < f p) → Continuous fun p =>
      P.gas.energy (f p / P.density (linePoint q₀ y₀ (max 0 (min H p.1))))
        (P.entropy (linePoint q₀ y₀ (max 0 (min H p.1)))) := fun f hf hf0 =>
    hP.gas_regular.contDiffOn.continuousOn.comp_continuous ((hf.div hρ fun p => (hρ0 p).ne').prodMk hs)
      fun p => ⟨div_pos (hf0 p) (hρ0 p), mem_univ _⟩
  have he1 := he _ h3 fun p => hm.trans_le (le_max_left _ _)
  have he2 := he _ continuous_const fun _ => one_pos
  unfold lineG Plasma.w
  simp only [norm_zero]
  refine ((((hρ.mul (he1.sub he2)).add (hρ.mul (hΦ'.sub hΦ))).add (((continuous_const.div h3 fun p => ?_).sub
    (hB.norm.pow 2)).div_const 2)).add (hQ'.mul h3)).sub hQ
  exact (hm.trans_le (le_max_left _ _)).ne'

/-- The undisplaced line has the energy zero. -/
theorem lineG_self (hF : P.IsVertical L₀ L₁ H) {m M q₀ y₀ b₀ : ℝ} (hm : m ≤ 1) (hM : 1 ≤ M)
    (hb : ∀ l ∈ Icc 0 H, P.field (linePoint q₀ y₀ l) 2 = b₀) :
    ∀ l ∈ Icc 0 H, lineG P H m M q₀ y₀ (l, l, 1) + b₀ ^ 2 / 2 = 0 := by
  intro l hl
  obtain ⟨e0, e1, -⟩ := hF.field_eq (linePoint q₀ y₀ l) ((mem_carrier hF).2 hl)
  have h1 : ‖P.field (linePoint q₀ y₀ l)‖ ^ 2 = b₀ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, e0, e1, hb l hl]
    ring
  rw [lineG_eq hl hl ⟨hm, hM⟩]
  simp only [Plasma.w, h1, norm_zero]
  ring

/-- The energy of a Lipschitz profile is integrable. -/
theorem integrable_profile {κ m M : ℝ} (hm : 0 < m) {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G) {D j : ℝ → ℝ} {K : ℝ≥0}
    (hD : LipschitzWith K D) (hmaps : ∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H) (hj : Measurable j) (hjm : ∀ l, j l ∈ Icc m M) :
    Integrable (fun l => G (l, l + D l, j l) + κ * (1 + deriv D l) ^ 2 / j l) (volume.restrict (Icc 0 H)) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := H)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := H)).prod (isCompact_Icc (a := m) (b := M)))).exists_bound_of_continuousOn
      hG.continuousOn
  have hDc := hD.continuous.measurable
  have h1 : Measurable fun l => G (l, l + D l, j l) + κ * (1 + deriv D l) ^ 2 / j l :=
    (hG.measurable.comp (measurable_id.prodMk ((measurable_id.add hDc).prodMk hj))).add
      ((((measurable_deriv D).const_add 1).pow_const 2).const_mul κ |>.div hj)
  refine Integrable.of_bound h1.aestronglyMeasurable (C + |κ| * (1 + K) ^ 2 / m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
  refine (norm_add_le _ _).trans (add_le_add (hC (l, l + D l, j l) ⟨hl, hmaps l hl, hjm l⟩) ?_)
  have h5 : 0 < j l := hm.trans_le (hjm l).1
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h5, abs_pow]
  have h7 : |1 + deriv D l| ≤ 1 + K :=
    (abs_add_le _ _).trans (add_le_add (by simp) (norm_deriv_le_of_lipschitz hD))
  have h6 : |1 + deriv D l| ^ 2 ≤ (1 + K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h7 2
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)) hm (hjm l).1

end Line

section Reduction

variable {P : Plasma} {L₀ L₁ H : ℝ}

/-- An admitted curve of negative energy gives a Lipschitz profile of negative energy over the heights `[0, H]`. -/
theorem exists_profile (hH : 0 < H) (hP : P.IsEquilibrium) (hF : P.IsVertical L₀ L₁ H) (hneg : ¬P.LineStable) :
    ∃ q₀ y₀ b₀ m M : ℝ, 0 < b₀ ∧ 0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧ (∀ l ∈ Icc 0 H, P.field (linePoint q₀ y₀ l) 2 = b₀) ∧
      ∃ (D j : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K D ∧ (∀ l, l ≤ 0 ∨ H ≤ l → D l = 0) ∧
        (∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H) ∧ Measurable j ∧ (∀ l, j l ∈ Icc m M) ∧
        ∫ l in Icc 0 H, (lineG P H m M q₀ y₀ (l, l + D l, j l) + b₀ ^ 2 / 2 * (1 + deriv D l) ^ 2 / j l) < 0 := by
  simp only [Plasma.LineStable, not_forall, not_le] at hneg
  obtain ⟨c, T, hc, x, J, hx, hE⟩ := hneg
  obtain ⟨b₀, hb, hbT, hfield, hct⟩ := line_eq hP hF hc
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = c 0 0 := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = c 0 1 := ⟨_, rfl⟩
  rw [← hq₀, ← hy₀] at hfield hct
  have hT := hc.pos
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl _, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_refl _⟩
  have hHb : H / b₀ = T := by rw [← hbT, mul_div_cancel_left₀ _ hb.ne']
  have hIcc : ∀ l ∈ Icc 0 H, l / b₀ ∈ Icc 0 T := fun l hl =>
    ⟨div_nonneg hl.1 hb.le, by rw [← hHb]; exact div_le_div_of_nonneg_right hl.2 hb.le⟩
  -- the curve
  obtain ⟨F, hFc, hFm, hF01, hFe⟩ := hx.deform
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have xmem : ∀ t ∈ Icc 0 T, x t ∈ P.region.carrier := fun t ht => by
    rw [← (hF01 t ht).2]
    exact hFm 1 h11 t ht
  have xcont : ContinuousOn x (Icc 0 T) := by
    have h1 : ContinuousOn (fun t => F 1 t) (Icc 0 T) :=
      hFc.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨h11, ht⟩
    exact h1.congr fun t ht => (hF01 t ht).2.symm
  have hc0 : c 0 2 = 0 := by
    have := congrArg (fun a : Space => a 2) (hct 0 h0T)
    simpa [linePoint_two] using this
  have hcT : c T 2 = H := by
    have := congrArg (fun a : Space => a 2) (hct T hTT)
    simpa [linePoint_two, hbT] using this
  have x0 : x 0 = c 0 := by
    rw [← (hF01 0 h0T).2]
    exact (hFe 1 h11).2 ((mem_held hF).2 (Or.inl hc0))
  have xT : x T = c T := by
    have h1 := (hFe 1 h11).1
    rw [(hF01 0 h0T).2, (hF01 T hTT).2, x0] at h1
    exact sub_left_injective h1
  -- the curve and the change of volume as functions of the height
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Space, X = fun l => x (l / b₀) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun l => J (l / b₀) := ⟨_, rfl⟩
  have hXs : PiecewiseSmooth H X := by
    have := piecewiseSmooth_div hx.smooth_curve hb
    rwa [hbT, ← hX] at this
  have hQs : PiecewiseSmooth H Q := by
    have := piecewiseSmooth_div hx.smooth_jacobian hb
    rwa [hbT, ← hQ] at this
  have hXm : ∀ l ∈ Icc 0 H, X l 2 ∈ Icc 0 H := fun l hl => by
    rw [hX]
    exact (mem_carrier hF).1 (xmem _ (hIcc l hl))
  have hXc : ContinuousOn X (Icc 0 H) := by
    rw [hX]
    exact xcont.comp (f := fun l => l / b₀) (by fun_prop) hIcc
  have hX0 : X 0 2 = 0 := by simp [hX, x0, hc0]
  have hXH : X H 2 = H := by simp [hX, hHb, xT, hcT]
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith hXs hXc
  obtain ⟨m₀, hm₀, M₀, hmM⟩ := hx.bounds
  have hQb : ∀ l ∈ Icc 0 H, Q l ∈ Icc (min m₀ 1) (max M₀ 1) := fun l hl => by
    have := hmM _ (hIcc l hl)
    rw [hQ]
    exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
  have hm : 0 < min m₀ 1 := lt_min hm₀ one_pos
  have hmM' : min m₀ 1 ≤ max M₀ 1 := (min_le_right _ _).trans (le_max_right _ _)
  have hQm := aestronglyMeasurable_of_piecewiseSmooth hQs
  -- the displacement, continued by zero
  let D : ℝ → ℝ := fun l => X (max 0 (min H l)) 2 - max 0 (min H l)
  let j : ℝ → ℝ := fun l => max (min m₀ 1) (min (max M₀ 1) (hQm.mk Q l))
  have hDe : ∀ l ∈ Icc 0 H, D l = X l 2 - l := fun l hl => by simp only [D, clamp_eq hl]
  have hcl : LipschitzWith 1 fun l : ℝ => max 0 (min H l) := (LipschitzWith.id.const_min H).const_max 0
  have hDL : LipschitzWith (K + 1) D := by
    refine LipschitzWith.of_dist_le_mul fun r s => ?_
    have h1 := hK.dist_le_mul _ (clamp_mem hH.le r) _ (clamp_mem hH.le s)
    have h2 := hcl.dist_le_mul r s
    rw [NNReal.coe_one, one_mul] at h2
    have h3 : |X (max 0 (min H r)) 2 - X (max 0 (min H s)) 2| ≤ dist (X (max 0 (min H r))) (X (max 0 (min H s))) := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (X (max 0 (min H r)) - X (max 0 (min H s))) 2
    have h4 : D r - D s = (X (max 0 (min H r)) 2 - X (max 0 (min H s)) 2)
        - (max 0 (min H r) - max 0 (min H s)) := by simp only [D]; ring
    rw [Real.dist_eq, h4, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    refine (abs_sub _ _).trans (add_le_add (h3.trans (h1.trans ?_)) h2)
    exact mul_le_mul_of_nonneg_left h2 K.coe_nonneg
  have hD0 : ∀ l, l ≤ 0 ∨ H ≤ l → D l = 0 := by
    rintro l (hl | hl)
    · have : max 0 (min H l) = 0 := max_eq_left ((min_le_right _ _).trans hl)
      simp only [D, this, hX0, sub_self]
    · have : max 0 (min H l) = H := by rw [min_eq_left hl, max_eq_right hH.le]
      simp only [D, this, hXH, sub_self]
  have hDm : ∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H := fun l hl => by
    rw [hDe l hl, add_sub_cancel]
    exact hXm l hl
  have hjm : Measurable j :=
    measurable_const.max (measurable_const.min hQm.stronglyMeasurable_mk.measurable)
  have hjb : ∀ l, j l ∈ Icc (min m₀ 1) (max M₀ 1) := fun l => clamp_mem hmM' _
  refine ⟨q₀, y₀, b₀, min m₀ 1, max M₀ 1, hb, hm, min_le_right _ _, le_max_right _ _, hfield, D, j, K + 1, hDL, hD0, hDm,
    hjm, hjb, ?_⟩
  -- the energy
  have hE1 : ∫ l in Icc 0 H, P.w (c (l / b₀)) (x (l / b₀)) (deriv x (l / b₀)) (J (l / b₀)) < 0 := by
    have h1 := intervalIntegral.integral_comp_div (a := 0) (b := H)
      (fun t => P.w (c t) (x t) (deriv x t) (J t)) hb.ne'
    rw [zero_div, hHb, intervalIntegral.integral_of_le hH.le, ← integral_Icc_eq_integral_Ioc] at h1
    rw [h1, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hb hE
  refine lt_of_le_of_lt (integral_mono_ae (integrable_profile hm (continuous_lineG hH.le hP hF hm q₀ y₀) hDL hDm hjm hjb)
    (Integrable.of_integral_ne_zero hE1.ne) ?_) hE1
  have h1 : ∀ᵐ l ∂volume.restrict (Icc 0 H), l ∈ Ioo 0 H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h1, hK.ae_differentiableWithinAt (μ := volume) measurableSet_Icc, hQm.ae_eq_mk] with l hl h2 h3
  have hl' : l ∈ Icc 0 H := ⟨hl.1.le, hl.2.le⟩
  have h4 : j l = J (l / b₀) := by
    simp only [j]
    rw [← h3, clamp_eq (hQb l hl'), hQ]
  have h5 : HasDerivAt X (deriv X l) l := (h2.differentiableAt (Icc_mem_nhds hl.1 hl.2)).hasDerivAt
  have h6 : HasDerivAt D (deriv X l 2 - 1) l := by
    have h7 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt l h5).sub
      (hasDerivAt_id l)
    refine h7.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hl.1 hl.2] with s hs using hDe s hs
  have h8 : deriv x (l / b₀) = b₀ • deriv X l := by
    have h9 : X = fun l => x (b₀⁻¹ * l) := by rw [hX]; ext1 l; rw [div_eq_inv_mul]
    rw [h9, deriv_comp_mul_left (c := b₀⁻¹) (f := x), smul_smul, mul_inv_cancel₀ hb.ne', one_smul, div_eq_inv_mul]
  have h10 : c (l / b₀) = linePoint q₀ y₀ l := by
    rw [hct _ (hIcc l hl'), mul_div_cancel₀ l hb.ne']
  have hj0 : 0 < J (l / b₀) := by rw [← h4]; exact hm.trans_le (hjb l).1
  have h11' : x (l / b₀) 2 = l + D l := by rw [hDe l hl', add_sub_cancel, hX]
  have h12 : (b₀ * deriv X l 2) ^ 2 ≤ ‖b₀ • deriv X l‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (b₀ • deriv X l) 2) 2
  rw [lineG_eq hl' (hDm l hl') (hjb l), h4, h6.deriv, h10, h8, w_eq _ (x (l / b₀)),
    w_height hF _ _ _ (xmem _ (hIcc l hl')) ((mem_carrier hF).2 (hDm l hl') : linePoint q₀ y₀ (l + D l) ∈ _) h11']
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hj0.le)
  calc b₀ ^ 2 / 2 * (1 + (deriv X l 2 - 1)) ^ 2 = (b₀ * deriv X l 2) ^ 2 / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h12 two_pos.le

/-- The energy of the plane maps on the line `q = q₀` differs from the energy of the profile by a term of the order `ε²`. -/
theorem planeEnergy_eq (hF : P.IsVertical L₀ L₁ H) {q₀ y₀ b₀ m M ε : ℝ} (hm : 0 < m)
    (hb : ∀ l ∈ Icc 0 H, P.field (linePoint q₀ y₀ l) 2 = b₀) {G : ℝ × ℝ × ℝ → ℝ} (hG : G = lineG P H m M q₀ y₀)
    (hGc : Continuous G) {D J : ℝ → ℝ}
    (hD : ContDiff ℝ ∞ D) (hJ : ContDiff ℝ ∞ J) (hJm : ∀ l, J l ∈ Icc m M) (hDm : ∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H)
    {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} (h1 : ∀ l ∈ Icc 0 H, Ψ 1 (q₀, l) = (q₀ - ε * D l, l + D l))
    (h2 : ∀ l ∈ Ioo 0 H, fderiv ℝ (Ψ 1) (q₀, l) (0, 1) = (-(ε * deriv D l), 1 + deriv D l)) :
    planeEnergy P true L₀ H y₀ Ψ J q₀ = (∫ l in Icc 0 H, (G (l, l + D l, J l)
      + b₀ ^ 2 / 2 * (1 + deriv D l) ^ 2 / J l)) + ε ^ 2 * ∫ l in Icc 0 H, b₀ ^ 2 / 2 * deriv D l ^ 2 / J l := by
  have hJ0 : ∀ l, J l ≠ 0 := fun l => (hm.trans_le (hJm l).1).ne'
  have hDc := hD.continuous
  have hJc := hJ.continuous
  have hD' : Continuous (deriv D) := hD.continuous_deriv (by simp)
  have c1 : Continuous fun l => G (l, l + D l, J l) + b₀ ^ 2 / 2 * (1 + deriv D l) ^ 2 / J l :=
    (hGc.comp (by fun_prop)).add (Continuous.div (by fun_prop) hJc hJ0)
  have c2 : Continuous fun l => b₀ ^ 2 / 2 * deriv D l ^ 2 / J l := Continuous.div (by fun_prop) hJc hJ0
  rw [← integral_const_mul, ← integral_add c1.integrableOn_Icc (c2.const_mul _ |>.integrableOn_Icc)]
  have h3 : alongRange true L₀ H = Icc 0 H := rfl
  rw [planeEnergy, h3, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  have hl' : l ∈ Icc 0 H := ⟨hl.1.le, hl.2.le⟩
  have h4 : P.strength true (place true y₀ ((q₀, l), 0)) = b₀ := hb l hl'
  have h5 : ‖axes true (b₀ • (((-(ε * deriv D l), 1 + deriv D l) : ℝ × ℝ), (0 : ℝ)))‖ ^ 2
      = b₀ ^ 2 * (1 + deriv D l) ^ 2 + b₀ ^ 2 * (ε ^ 2 * deriv D l ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [axes]
    ring
  have h6 : (1 : ℝ) + 1 * (J l - 1) = J l := by ring
  have h7 : place true y₀ ((q₀ - ε * D l, l + D l), 0) ∈ P.region.carrier := (mem_carrier hF).2 (hDm l hl')
  have h8 : linePoint q₀ y₀ (l + D l) ∈ P.region.carrier := (mem_carrier hF).2 (hDm l hl')
  simp only [planeW]
  rw [h1 l hl', h2 l hl, h4, h6, w_eq, h5, w_height hF _ _ _ h7 h8 rfl, hG, lineG_eq hl' (hDm l hl') (hJm l)]
  change P.w (linePoint q₀ y₀ l) _ _ _ + _ = _
  have := hJ0 l
  field_simp
  ring

end Reduction

end VerticalCurve

/-- If an admitted curve lowers the energy of a line of a vertical field, there is a family of plane maps that respects the
layer, starts at the identity, and moves a line to a curve of negative energy. -/
theorem exists_plane_family_vertical {P : Plasma} {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    (hP : P.IsEquilibrium) (hF : P.IsVertical L₀ L₁ H) (hneg : ¬P.LineStable) :
    ∃ (q₀ y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ), IsPlaneFamily true L₀ H Ψ J ∧
      planeEnergy P true L₀ H y₀ Ψ J q₀ < 0 := by
  obtain ⟨q₀, y₀, b₀, m, M, hb, hm, hm1, hM, hfield, D₀, j, K, hD₀, h0, hmaps, hj, hjm, hE⟩ :=
    VerticalCurve.exists_profile hH hP hF hneg
  have hG := VerticalCurve.continuous_lineG (M := M) hH.le hP hF hm q₀ y₀
  obtain ⟨δ, D, J, hδ, hδH, hD, hJ, hJm, h1, h2, h3⟩ := VerticalCurve.exists_smooth_profile hH hm hm1 hM hG
    (VerticalCurve.lineG_self hF hm1 hM hfield) hD₀ h0 hmaps hj hjm hE
  have hDm : ∀ l ∈ Icc 0 H, l + D l ∈ Icc 0 H := by
    intro l hl
    by_cases h4 : l ≤ δ ∨ H - δ ≤ l
    · rw [(h1 l h4).1, add_zero]
      exact hl
    · push Not at h4
      have := h2 l ⟨h4.1.le, h4.2.le⟩
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- the scale `ε`
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < L₀ / H ∧ (∫ l in Icc 0 H, (VerticalCurve.lineG P H m M q₀ y₀ (l, l + D l, J l)
      + b₀ ^ 2 / 2 * (1 + deriv D l) ^ 2 / J l)) + ε ^ 2 * (∫ l in Icc 0 H, b₀ ^ 2 / 2 * deriv D l ^ 2 / J l) < 0 := by
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos h₀ hH))) ?_
    have h5 : Continuous fun ε : ℝ => (∫ l in Icc 0 H, (VerticalCurve.lineG P H m M q₀ y₀ (l, l + D l, J l)
      + b₀ ^ 2 / 2 * (1 + deriv D l) ^ 2 / J l)) + ε ^ 2 * (∫ l in Icc 0 H, b₀ ^ 2 / 2 * deriv D l ^ 2 / J l) := by
      fun_prop
    have h6 := (h5.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine h6.eventually (gt_mem_nhds ?_)
    simpa using h3
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hp : H < L₀ / ε := by
    rw [lt_div_iff₀ hε0, mul_comm]
    exact (lt_div_iff₀ hH).1 hε1
  obtain ⟨Ψ, hΨ, h7, h8⟩ := VerticalCurve.exists_family (q₀ := q₀) (a := δ / 2) (a' := δ) (b' := H - δ) (b := H - δ / 2)
    h₀ hε0 hp (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hD hJ
    (fun l => hm.trans_le (hJm l).1) (fun l => (hJm l).2) h1 h2
  refine ⟨q₀, y₀, Ψ, J, hΨ, ?_⟩
  rw [VerticalCurve.planeEnergy_eq hF hm hfield rfl hG hD hJ hJm hDm h7 h8]
  exact hε2

end PlasmaEnergy
