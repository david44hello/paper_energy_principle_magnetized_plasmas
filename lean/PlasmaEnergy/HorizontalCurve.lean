-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.PlaneEnergy
public import PlasmaEnergy.Smoothing
public import PlasmaEnergy.Tent

public section

/-!
# From a curve of negative energy to a family of plane maps: horizontal field
-/

open scoped ContDiff Topology NNReal
open MeasureTheory Set Filter

namespace PlasmaEnergy

namespace HorizontalCurve

/-- Bounded pointwise convergence passes to the integral of a continuous function. -/
theorem tendsto_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {G : E → ℝ} (hG : Continuous G) {L R : ℝ} {f : ℕ → ℝ → E} {f₀ : ℝ → E} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n, ∀ l ∈ Icc 0 L, ‖f n l‖ ≤ R) (ht : ∀ᵐ l, Tendsto (fun n => f n l) atTop (𝓝 (f₀ l))) :
    Tendsto (fun n => ∫ l in Icc 0 L, G (f n l)) atTop (𝓝 (∫ l in Icc 0 L, G (f₀ l))) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hG.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · exact (hG.measurable.comp (hm n)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun l hl => hC _ ?_
    simpa using hb n l hl
  · exact (ae_restrict_of_ae ht).mono fun l hl => (hG.tendsto _).comp hl

/-- A continuous function of bounded measurable functions is integrable. -/
theorem integrableOn_comp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {G : E → ℝ} (hG : Continuous G) {a b R : ℝ} {f : ℝ → E} (hm : Measurable f) (hb : ∀ l ∈ Icc a b, ‖f l‖ ≤ R) :
    IntegrableOn (fun l => G (f l)) (Icc a b) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hG.continuousOn
  refine Measure.integrableOn_of_bounded (M := B) (by simp) (hG.measurable.comp hm).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun l hl => hB _ ?_
  rw [mem_closedBall_zero_iff]
  exact hb l hl

/-- The variables of the integrand: the place along the line, the height of the line, the height of the curve, the two
components of the velocity, and the change of volume. -/
abbrev Vars := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

theorem norm_vars_le {l z₀ z v w j R : ℝ} (h1 : |l| ≤ R) (h2 : |z₀| ≤ R) (h3 : |z| ≤ R) (h4 : |v| ≤ R) (h5 : |w| ≤ R)
    (h6 : |j| ≤ R) : ‖((l, z₀, z, v, w, j) : Vars)‖ ≤ R := by
  simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem tendsto_inv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem inv_nat_mem (n : ℕ) : 0 < (1 : ℝ) / (n + 1) ∧ (1 : ℝ) / (n + 1) ≤ 1 := by
  have h : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one h]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The first step: the curve becomes a graph over the line, and the line and the curve leave the plates. -/
theorem exists_graph {G : Vars → ℝ} (hG : Continuous G)
    (hmono : ∀ l z₀ z v v' w j, |v'| ≤ |v| → G (l, z₀, z, v', w, j) ≤ G (l, z₀, z, v, w, j))
    {L H m M C : ℝ} {K : ℝ≥0} (hL : 0 < L) (hH : 0 < H) {z₀ : ℝ} (hz₀ : z₀ ∈ Icc 0 H)
    {ζ g j : ℝ → ℝ} (hζ : LipschitzWith K ζ) (hζp : ∀ l, ζ (l + L) = ζ l) (hζH : ∀ l, ζ l ∈ Icc 0 H)
    (hg : Measurable g) (hgp : ∀ l, g (l + L) = g l) (hgb : ∀ l, |g l| ≤ C) (hgi : ∫ l in Icc 0 L, g l = L)
    (hj : Measurable j) (hjb : ∀ l, j l ∈ Icc m M)
    (hneg : ∫ l in Icc 0 L, G (l, z₀, ζ l, g l, deriv ζ l, j l) < 0) :
    ∃ (q₀ d r C' : ℝ) (ζ' g' : ℝ → ℝ), 0 < d ∧ q₀ ∈ Icc d (H - d) ∧ LipschitzWith K ζ' ∧ (∀ l, ζ' (l + L) = ζ' l) ∧
      (∀ l, ζ' l ∈ Icc d (H - d)) ∧ Measurable g' ∧ (∀ l, g' (l + L) = g' l) ∧ 0 < r ∧ (∀ l, g' l ∈ Icc r C') ∧
      ∫ l in Icc 0 L, g' l = L ∧ ∫ l in Icc 0 L, G (l, q₀, ζ' l, g' l, deriv ζ' l, j l) < 0 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgb 0)
  have hgint : IntegrableOn (fun l => |g l|) (Icc 0 L) :=
    Measure.integrableOn_of_bounded (M := C) (by simp) hg.abs.aestronglyMeasurable
      (ae_of_all _ fun l => by simpa using hgb l)
  set I : ℝ := ∫ l in Icc 0 L, |g l| with hI
  have hLI : L ≤ I := by
    calc L = ∫ l in Icc 0 L, g l := hgi.symm
      _ ≤ |∫ l in Icc 0 L, g l| := le_abs_self _
      _ ≤ I := abs_integral_le_integral_abs
  have hI0 : 0 < I := hL.trans_le hLI
  let e : ℕ → ℝ := fun n => 1 / (n + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_inv_nat
  have he0 : ∀ n, 0 < e n ∧ e n ≤ 1 := inv_nat_mem
  let gn : ℕ → ℝ → ℝ := fun n l => L * (|g l| + e n) / (I + e n * L)
  have hden : ∀ n, 0 < I + e n * L := fun n => by have := mul_pos (he0 n).1 hL; linarith
  let zn : ℕ → ℝ := fun n => (1 - e n) * z₀ + e n * (H / 2)
  let ζn : ℕ → ℝ → ℝ := fun n l => (1 - e n) * ζ l + e n * (H / 2)
  have hgnm : ∀ n, Measurable (gn n) := fun n => ((hg.abs.add_const _).const_mul _).div_const _
  have hgn_le : ∀ n l, gn n l ∈ Icc (L * e n / (I + e n * L)) (C + 1) := by
    intro n l
    have h1 := (he0 n).1
    have h2 := (he0 n).2
    refine ⟨div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (g l)]) (hden n).le, ?_⟩
    rw [div_le_iff₀ (hden n)]
    have h3 : L * (|g l| + e n) ≤ L * (C + 1) := by nlinarith [hgb l]
    have h4 : (C + 1) * L ≤ (C + 1) * (I + e n * L) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    linarith
  have hderiv : ∀ n l, deriv (ζn n) l = (1 - e n) * deriv ζ l := by
    intro n l
    simp only [ζn, deriv_add_const, deriv_const_mul_field]
  have hdζ : ∀ l, |deriv ζ l| ≤ K := fun l => by
    simpa using norm_deriv_le_of_lipschitz (x₀ := l) hζ
  -- the limit of the energies
  have hlim : Tendsto (fun n => ∫ l in Icc 0 L, G (l, zn n, ζn n l, gn n l, deriv (ζn n) l, j l)) atTop
      (𝓝 (∫ l in Icc 0 L, G (l, z₀, ζ l, L * |g l| / I, deriv ζ l, j l))) := by
    refine tendsto_integral hG (f := fun n l => ((l, zn n, ζn n l, gn n l, deriv (ζn n) l, j l) : Vars))
      (f₀ := fun l => (l, z₀, ζ l, L * |g l| / I, deriv ζ l, j l)) (R := max (max L H) (max (C + 1) (max K (max (-m) M))))
      (fun n => ?_) (fun n l hl => ?_) (ae_of_all _ fun l => ?_)
    · have h1 : Measurable (ζn n) := ((hζ.continuous.measurable.const_mul _).add_const _)
      have h2 : Measurable (deriv (ζn n)) := measurable_deriv _
      exact measurable_id.prodMk (measurable_const.prodMk (h1.prodMk ((hgnm n).prodMk (h2.prodMk hj))))
    · have h1 := (he0 n).1
      have h2 := (he0 n).2
      have h3 : ∀ z ∈ Icc 0 H, |(1 - e n) * z + e n * (H / 2)| ≤ H := by
        intro z hz
        rw [abs_le]
        constructor <;> nlinarith [hz.1, hz.2, mul_nonneg (sub_nonneg.2 h2) hz.1, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hz.2)]
      refine norm_vars_le ?_ ?_ ?_ ?_ ?_ ?_
      · rw [abs_of_nonneg hl.1]; exact hl.2.trans (by simp)
      · exact (h3 _ hz₀).trans (by simp)
      · exact (h3 _ (hζH l)).trans (by simp)
      · have h4 := hgn_le n l
        have h5 : 0 ≤ gn n l := le_trans (div_nonneg (mul_nonneg hL.le h1.le) (hden n).le) h4.1
        rw [abs_of_nonneg h5]
        exact h4.2.trans (by simp)
      · rw [hderiv, abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
        have h4 : (1 - e n) * |deriv ζ l| ≤ 1 * K :=
          mul_le_mul (by linarith) (hdζ l) (abs_nonneg _) zero_le_one
        rw [one_mul] at h4
        exact h4.trans (by simp)
      · have h4 := hjb l
        have h5 : |j l| ≤ max (-m) M := abs_le.2 ⟨by linarith [le_max_left (-m) M, h4.1], h4.2.trans (le_max_right _ _)⟩
        exact h5.trans (by simp)
    · have h1 : Tendsto (fun n => 1 - e n) atTop (𝓝 1) := by simpa using he.const_sub 1
      have h2 : ∀ z : ℝ, Tendsto (fun n => (1 - e n) * z + e n * (H / 2)) atTop (𝓝 z) := fun z => by
        simpa using (h1.mul_const z).add (he.mul_const (H / 2))
      have h3 : Tendsto (fun n => gn n l) atTop (𝓝 (L * |g l| / I)) := by
        have h4 : Tendsto (fun n => L * (|g l| + e n)) atTop (𝓝 (L * |g l|)) := by
          simpa using (he.const_add |g l|).const_mul L
        have h5 : Tendsto (fun n => I + e n * L) atTop (𝓝 I) := by
          simpa using (he.mul_const L).const_add I
        exact h4.div h5 hI0.ne'
      have h4 : Tendsto (fun n => deriv (ζn n) l) atTop (𝓝 (deriv ζ l)) := by
        simp only [hderiv]
        simpa using h1.mul_const (deriv ζ l)
      exact tendsto_const_nhds.prodMk_nhds ((h2 z₀).prodMk_nhds ((h2 (ζ l)).prodMk_nhds
        (h3.prodMk_nhds (h4.prodMk_nhds tendsto_const_nhds))))
  have hle : ∫ l in Icc 0 L, G (l, z₀, ζ l, L * |g l| / I, deriv ζ l, j l) < 0 := by
    refine lt_of_le_of_lt ?_ hneg
    have hint : ∀ h : ℝ → ℝ, Measurable h → (∀ l, |h l| ≤ C) →
        IntegrableOn (fun l => G (l, z₀, ζ l, h l, deriv ζ l, j l)) (Icc 0 L) := by
      intro h hh hhC
      refine integrableOn_comp hG (R := max (max L H) (max C (max K (max (-m) M))))
        (f := fun l => ((l, z₀, ζ l, h l, deriv ζ l, j l) : Vars)) (measurable_id.prodMk (measurable_const.prodMk
          (hζ.continuous.measurable.prodMk (hh.prodMk ((measurable_deriv _).prodMk hj))))) fun l hl => ?_
      refine norm_vars_le ?_ ?_ ?_ ?_ ?_ ?_
      · rw [abs_of_nonneg hl.1]; exact hl.2.trans (by simp)
      · rw [abs_of_nonneg hz₀.1]; exact hz₀.2.trans (by simp)
      · rw [abs_of_nonneg (hζH l).1]; exact (hζH l).2.trans (by simp)
      · exact (hhC l).trans (by simp)
      · exact (hdζ l).trans (by simp)
      · have h4 := hjb l
        have h5 : |j l| ≤ max (-m) M := abs_le.2 ⟨by linarith [le_max_left (-m) M, h4.1], h4.2.trans (le_max_right _ _)⟩
        exact h5.trans (by simp)
    have habs : ∀ l, |L * |g l| / I| ≤ |g l| := by
      intro l
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hI0]
      nlinarith [abs_nonneg (g l)]
    refine setIntegral_mono (hint _ ((hg.abs.const_mul _).div_const _) fun l => (habs l).trans (hgb l)) (hint _ hg hgb)
      fun l => hmono _ _ _ _ _ _ _ (habs l)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hle).exists
  have h1 := (he0 n).1
  have h2 := (he0 n).2
  have h3 : ∀ z ∈ Icc 0 H, (1 - e n) * z + e n * (H / 2) ∈ Icc (e n * (H / 2)) (H - e n * (H / 2)) := by
    intro z hz
    constructor <;> nlinarith [hz.1, hz.2, mul_nonneg (sub_nonneg.2 h2) hz.1, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hz.2)]
  refine ⟨zn n, e n * (H / 2), L * e n / (I + e n * L), C + 1, ζn n, gn n, by positivity, h3 _ hz₀, ?_, ?_,
    fun l => h3 _ (hζH l), hgnm n, ?_, div_pos (mul_pos hL h1) (hden n), hgn_le n, ?_, hn⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h4 := hζ.dist_le_mul x y
    simp only [ζn, Real.dist_eq] at h4 ⊢
    rw [show (1 - e n) * ζ x + e n * (H / 2) - ((1 - e n) * ζ y + e n * (H / 2)) = (1 - e n) * (ζ x - ζ y) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
    nlinarith [abs_nonneg (ζ x - ζ y)]
  · intro l
    simp only [ζn, hζp]
  · intro l
    simp only [gn, hgp]
  · simp only [gn]
    rw [integral_div, integral_const_mul, integral_add hgint (by simp)]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Icc, sub_zero,
      max_eq_left hL.le, smul_eq_mul]
    rw [← hI, div_eq_iff (hden n).ne']
    ring

/-- The second step: smooth data. -/
theorem exists_smooth_graph {G : Vars → ℝ} (hG : Continuous G) {L H m M d r C q₀ : ℝ} {K : ℝ≥0} (hL : 0 < L)
    (hd : 0 < d) (hr : 0 < r) (hq₀ : q₀ ∈ Icc d (H - d))
    {ζ g j : ℝ → ℝ} (hζ : LipschitzWith K ζ) (hζp : ∀ l, ζ (l + L) = ζ l) (hζH : ∀ l, ζ l ∈ Icc d (H - d))
    (hg : Measurable g) (hgp : ∀ l, g (l + L) = g l) (hgb : ∀ l, g l ∈ Icc r C) (hgi : ∫ l in Icc 0 L, g l = L)
    (hj : Measurable j) (hjp : ∀ l, j (l + L) = j l) (hjb : ∀ l, j l ∈ Icc m M)
    (hneg : ∫ l in Icc 0 L, G (l, q₀, ζ l, g l, deriv ζ l, j l) < 0) :
    ∃ (r' : ℝ) (ζ' g' j' : ℝ → ℝ), 0 < r' ∧ ContDiff ℝ ∞ ζ' ∧ (∀ l, ζ' (l + L) = ζ' l) ∧
      (∀ l, ζ' l ∈ Icc (d / 2) (H - d / 2)) ∧ ContDiff ℝ ∞ g' ∧ (∀ l, g' (l + L) = g' l) ∧ (∀ l, r' ≤ g' l) ∧
      ∫ l in Icc 0 L, g' l = L ∧ ContDiff ℝ ∞ j' ∧ (∀ l, j' (l + L) = j' l) ∧ (∀ l, j' l ∈ Icc m M) ∧
      ∫ l in Icc 0 L, G (l, q₀, ζ' l, g' l, deriv ζ' l, j' l) < 0 := by
  have hC : 0 < C := hr.trans_le ((hgb 0).1.trans (hgb 0).2)
  obtain ⟨ζn, hζ1, hζ2, hζ3, hζ4, hζ5, -⟩ := exists_smooth_lipschitz hζ hζp
  obtain ⟨gn, hg1, hg2, hg3, hg4, -⟩ := exists_smooth_bounded hg hgb hgp
  obtain ⟨jn, hj1, hj2, hj3, hj4, -⟩ := exists_smooth_bounded hj hjb hjp
  let I : ℕ → ℝ := fun n => ∫ l in Icc 0 L, gn n l
  have hgint : ∀ n, IntegrableOn (gn n) (Icc 0 L) := fun n => (hg1 n).continuous.continuousOn.integrableOn_Icc
  have hconst : ∀ a : ℝ, ∫ _ in Icc (0 : ℝ) L, a = a * L := by
    intro a
    simp [hL.le, mul_comm]
  have hIr : ∀ n, r * L ≤ I n := by
    intro n
    rw [← hconst]
    exact setIntegral_mono (by simp) (hgint n) fun l => (hg3 n l).1
  have hIC : ∀ n, I n ≤ C * L := by
    intro n
    rw [← hconst]
    exact setIntegral_mono (hgint n) (by simp) fun l => (hg3 n l).2
  have hI0 : ∀ n, 0 < I n := fun n => (mul_pos hr hL).trans_le (hIr n)
  have hIlim : Tendsto I atTop (𝓝 L) := by
    have h := tendsto_integral (continuous_id (X := ℝ)) (L := L) (R := C) (f := gn) (f₀ := g)
      (fun n => (hg1 n).continuous.measurable)
      (fun n l _ => by
        rw [Real.norm_eq_abs, abs_of_pos (hr.trans_le (hg3 n l).1)]
        exact (hg3 n l).2) hg4
    simpa only [id, hgi] using h
  let G' : ℕ → ℝ → ℝ := fun n l => L / I n * gn n l
  have hG'r : ∀ n l, r / C ≤ G' n l := by
    intro n l
    have h1 : 1 / C ≤ L / I n := by
      rw [div_le_div_iff₀ hC (hI0 n)]
      linarith [hIC n]
    calc r / C = 1 / C * r := by ring
      _ ≤ L / I n * gn n l := mul_le_mul h1 (hg3 n l).1 hr.le (div_pos hL (hI0 n)).le
  have hG'C : ∀ n l, G' n l ≤ C / r := by
    intro n l
    have h1 : L / I n ≤ 1 / r := by
      rw [div_le_div_iff₀ (hI0 n) hr]
      linarith [hIr n]
    calc L / I n * gn n l ≤ 1 / r * C :=
          mul_le_mul h1 (hg3 n l).2 (hr.le.trans (hg3 n l).1) (by positivity)
      _ = C / r := by ring
  have hζlim : ∀ l, Tendsto (fun n => ζn n l) atTop (𝓝 (ζ l)) := by
    intro l
    have h1 : Tendsto (fun n : ℕ => (K : ℝ) / (n + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ)
      simpa [div_eq_mul_inv] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hζ3 n l) h1
  have hK1 : ∀ n : ℕ, (K : ℝ) / (n + 1) ≤ K := fun n =>
    div_le_self K.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hlim : Tendsto (fun n => ∫ l in Icc 0 L, G (l, q₀, ζn n l, G' n l, deriv (ζn n) l, jn n l)) atTop
      (𝓝 (∫ l in Icc 0 L, G (l, q₀, ζ l, g l, deriv ζ l, j l))) := by
    refine tendsto_integral hG (f := fun n l => ((l, q₀, ζn n l, G' n l, deriv (ζn n) l, jn n l) : Vars))
      (f₀ := fun l => (l, q₀, ζ l, g l, deriv ζ l, j l)) (R := max (max L (H + K)) (max (C / r) (max K (max (-m) M))))
      (fun n => ?_) (fun n l hl => ?_) ?_
    · exact measurable_id.prodMk (measurable_const.prodMk ((hζ1 n).continuous.measurable.prodMk
        (((hg1 n).continuous.measurable.const_mul _).prodMk ((measurable_deriv _).prodMk
          (hj1 n).continuous.measurable))))
    · refine norm_vars_le ?_ ?_ ?_ ?_ ?_ ?_
      · rw [abs_of_nonneg hl.1]; exact hl.2.trans (by simp)
      · rw [abs_of_nonneg (hd.le.trans hq₀.1)]
        have h1 : q₀ ≤ H + K := by linarith [hq₀.2, K.2, (K.2 : (0 : ℝ) ≤ K)]
        exact h1.trans (by simp)
      · have h1 : |ζn n l| ≤ H + K := by
          have h2 := abs_le.1 ((hζ3 n l).trans (hK1 n))
          have h3 := hζH l
          have h4 : (0 : ℝ) ≤ K := K.2
          rw [abs_le]
          constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
        exact h1.trans (by simp)
      · rw [abs_of_pos ((div_pos hr hC).trans_le (hG'r n l))]
        exact (hG'C n l).trans (by simp)
      · exact (hζ4 n l).trans (by simp)
      · have h4 := hj3 n l
        have h5 : |jn n l| ≤ max (-m) M :=
          abs_le.2 ⟨by linarith [le_max_left (-m) M, h4.1], h4.2.trans (le_max_right _ _)⟩
        exact h5.trans (by simp)
    · filter_upwards [hζ5, hg4, hj4] with l h1 h2 h3
      have h4 : Tendsto (fun n => G' n l) atTop (𝓝 (g l)) := by
        have h5 : Tendsto (fun n => L / I n) atTop (𝓝 1) := by
          have h6 := (tendsto_const_nhds (x := L)).div hIlim hL.ne'
          rwa [div_self hL.ne'] at h6
        simpa using h5.mul h2
      exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ((hζlim l).prodMk_nhds
        (h4.prodMk_nhds (h1.prodMk_nhds h3))))
  have hsmall : ∀ᶠ n : ℕ in atTop, (K : ℝ) / (n + 1) < d / 2 := by
    have h1 : Tendsto (fun n : ℕ => (K : ℝ) / (n + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ)
      simpa [div_eq_mul_inv] using this
    exact h1.eventually_lt_const (by positivity)
  obtain ⟨n, hn, hn'⟩ := ((hlim.eventually_lt_const hneg).and hsmall).exists
  refine ⟨r / C, ζn n, G' n, jn n, div_pos hr hC, hζ1 n, hζ2 n, fun l => ?_, contDiff_const.mul (hg1 n), fun l => ?_,
    hG'r n, ?_, hj1 n, hj2 n, hj3 n, hn⟩
  · have h2 := abs_le.1 ((hζ3 n l).trans hn'.le)
    have h3 := hζH l
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · simp only [G', hg2]
  · simp only [G']
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ (hI0 n).ne'

/-- A strictly increasing continuous function at a bounded distance from the identity is one-to-one and onto. -/
theorem bijective_of_near_id {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMono h) {C : ℝ} (hC : ∀ x, |h x - x| ≤ C) :
    Function.Bijective h := by
  refine ⟨hm.injective, hc.surjective ?_ ?_⟩
  · refine tendsto_atTop_mono (f := fun x => x + -C) (fun x => ?_) (tendsto_atTop_add_const_right _ _ tendsto_id)
    linarith [(abs_le.1 (hC x)).1]
  · refine tendsto_atBot_mono (f := fun x => x + C) (fun x => ?_) (tendsto_atBot_add_const_right _ _ tendsto_id)
    linarith [(abs_le.1 (hC x)).2]

/-- The primitive of a positive smooth periodic function. -/
theorem exists_primitive {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hg : ContDiff ℝ ∞ g) (hgp : ∀ l, g (l + L) = g l)
    (hgi : ∫ l in Icc 0 L, g l = L) :
    ∃ X : ℝ → ℝ, ContDiff ℝ ∞ X ∧ (∀ l, HasDerivAt X (g l) l) ∧ (∀ l, X (l + L) = X l + L) := by
  have hd : ∀ l, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g l) l := fun l =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, g t, ?_, hd, fun l => ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun l => (hd l).differentiableAt, ?_⟩
    rw [show deriv (fun x => ∫ t in (0 : ℝ)..x, g t) = g from funext fun l => (hd l).deriv]
    exact hg
  · have h1 : Function.Periodic g L := hgp
    have h2 := h1.intervalIntegral_add_eq l 0
    have h3 : ∫ t in (0 : ℝ)..(0 + L), g t = L := by
      rw [zero_add, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc, hgi]
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.continuous.intervalIntegrable 0 l)
      (hg.continuous.intervalIntegrable l (l + L)), h2, h3]

/-- The tent with a fixed top. -/
theorem exists_fixed_tent {a a' b' b q₀ : ℝ} (ha : a < a') (hb : b' < b) (hq : q₀ ∈ Icc a' b') : ∃ β : ℝ → ℝ,
    ContDiff ℝ ∞ β ∧ β q₀ = 1 ∧ (∀ q, q ≤ a ∨ b ≤ q → β q = 0) ∧ (∀ q, β q ∈ Icc (0 : ℝ) 1) ∧
    ∀ D, a' ≤ q₀ + D → q₀ + D ≤ b' → ∀ c ∈ Icc (0 : ℝ) 1, ∀ q, 0 < 1 + c * D * deriv β q := by
  obtain ⟨β, ⟨r, hr, h1⟩, h2, h3, h4, h5⟩ := exists_tent ha hb (hq.1.trans hq.2)
  refine ⟨β q₀, ?_, h2 q₀ hq, h3 q₀ hq, h4 q₀, h5 q₀ hq⟩
  rw [← contDiffOn_univ]
  refine h1.comp (f := fun q : ℝ => (q₀, q)) (contDiff_const.prodMk contDiff_id).contDiffOn fun q _ => ?_
  exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, mem_univ _⟩

/-- The maps: each line of the plane becomes a graph over it, near the height `q₀` the curve `(ζ, X)`. -/
def planeMap (q₀ : ℝ) (β ζ X : ℝ → ℝ) (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 + c * (ζ u.2 - q₀) * β u.1, (1 - c) * u.2 + c * X u.2)

section maps

variable {q₀ a a' b' b L H : ℝ} {β ζ X g : ℝ → ℝ}

theorem contDiff_planeMap (hβ : ContDiff ℝ ∞ β) (hζ : ContDiff ℝ ∞ ζ) (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => planeMap q₀ β ζ X p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
  exact (h1.add ((h0.mul ((hζ.comp h2).sub contDiff_const)).mul (hβ.comp h1))).prodMk
    (((contDiff_const.sub h0).mul h2).add (h0.mul (hX.comp h2)))

theorem differentiable_planeMap (hβ : ContDiff ℝ ∞ β) (hζ : ContDiff ℝ ∞ ζ) (hX : ContDiff ℝ ∞ X) (c : ℝ) :
    Differentiable ℝ (planeMap q₀ β ζ X c) :=
  ((contDiff_planeMap (q₀ := q₀) hβ hζ hX).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun u : ℝ × ℝ =>
    (c, u))).differentiable (by simp)

theorem fderiv_planeMap_fst (hβ : ContDiff ℝ ∞ β) (hζ : ContDiff ℝ ∞ ζ) (hX : ContDiff ℝ ∞ X) (c : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ (planeMap q₀ β ζ X c) u (1, 0) = (1 + c * (ζ u.2 - q₀) * deriv β u.1, 0) := by
  have h1 : HasDerivAt (fun q : ℝ => (q, u.2)) ((1 : ℝ), (0 : ℝ)) u.1 :=
    (hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2)
  have h2 := (differentiable_planeMap (q₀ := q₀) hβ hζ hX c u).hasFDerivAt.comp_hasDerivAt u.1 (f := fun q : ℝ => (q, u.2)) h1
  have h4 : HasDerivAt (fun q : ℝ => q + c * (ζ u.2 - q₀) * β q) (1 + c * (ζ u.2 - q₀) * deriv β u.1) u.1 :=
    (hasDerivAt_id' u.1).fun_add (((hβ.differentiable (by simp) u.1).hasDerivAt).const_mul _)
  have h3 : HasDerivAt (fun q : ℝ => planeMap q₀ β ζ X c (q, u.2)) (1 + c * (ζ u.2 - q₀) * deriv β u.1, 0) u.1 :=
    h4.prodMk (hasDerivAt_const u.1 ((1 - c) * u.2 + c * X u.2))
  exact h2.unique h3

theorem fderiv_planeMap_snd (hβ : ContDiff ℝ ∞ β) (hζ : ContDiff ℝ ∞ ζ) (hX : ContDiff ℝ ∞ X)
    (hXg : ∀ l, HasDerivAt X (g l) l) (c : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ (planeMap q₀ β ζ X c) u (0, 1) = (c * deriv ζ u.2 * β u.1, 1 - c + c * g u.2) := by
  have h1 : HasDerivAt (fun l : ℝ => (u.1, l)) ((0 : ℝ), (1 : ℝ)) u.2 :=
    (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
  have h2 := (differentiable_planeMap (q₀ := q₀) hβ hζ hX c u).hasFDerivAt.comp_hasDerivAt u.2 (f := fun l : ℝ => (u.1, l)) h1
  have h3 : HasDerivAt (fun l : ℝ => planeMap q₀ β ζ X c (u.1, l)) (c * deriv ζ u.2 * β u.1, 1 - c + c * g u.2) u.2 := by
    have h4 : HasDerivAt ζ (deriv ζ u.2) u.2 := (hζ.differentiable (by simp) u.2).hasDerivAt
    have h5 : HasDerivAt (fun l : ℝ => u.1 + c * (ζ l - q₀) * β u.1) (c * deriv ζ u.2 * β u.1) u.2 :=
      (((h4.sub_const q₀).const_mul c).mul_const (β u.1)).const_add u.1
    have h6 : HasDerivAt (fun l : ℝ => (1 - c) * l + c * X l) (1 - c + c * g u.2) u.2 := by
      simpa using ((hasDerivAt_id' u.2).const_mul (1 - c)).fun_add ((hXg u.2).const_mul c)
    exact h5.prodMk h6
  exact h2.unique h3

theorem det_planeMap (hβ : ContDiff ℝ ∞ β) (hζ : ContDiff ℝ ∞ ζ) (hX : ContDiff ℝ ∞ X)
    (hXg : ∀ l, HasDerivAt X (g l) l) (c : ℝ) (u : ℝ × ℝ) :
    (fderiv ℝ (planeMap q₀ β ζ X c) u).det = (1 + c * (ζ u.2 - q₀) * deriv β u.1) * (1 - c + c * g u.2) := by
  rw [det_plane, fderiv_planeMap_fst hβ hζ hX, fderiv_planeMap_snd hβ hζ hX hXg]
  ring

/-- For positive slopes and a tent that is flat enough, the maps are a family that respects the layer. -/
theorem isPlaneFamily_planeMap {J : ℝ → ℝ} {m M r : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hbH : b ≤ H)
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ q, q ≤ a ∨ b ≤ q → β q = 0) (hβ1 : ∀ q, β q ∈ Icc (0 : ℝ) 1)
    (hβd : ∀ D, a' ≤ q₀ + D → q₀ + D ≤ b' → ∀ c ∈ Icc (0 : ℝ) 1, ∀ q, 0 < 1 + c * D * deriv β q)
    (hab : a < b) (hζ : ContDiff ℝ ∞ ζ) (hζp : ∀ l, ζ (l + L) = ζ l) (hζm : ∀ l, ζ l ∈ Icc a' b')
    (hX : ContDiff ℝ ∞ X) (hXg : ∀ l, HasDerivAt X (g l) l) (hXp : ∀ l, X (l + L) = X l + L) (hr : 0 < r)
    (hg : ∀ l, r ≤ g l) (hJ : ContDiff ℝ ∞ J) (hJp : ∀ l, J (l + L) = J l) (hm : 0 < m) (hJm : ∀ l, J l ∈ Icc m M) :
    IsPlaneFamily false L H (planeMap q₀ β ζ X) J := by
  have hD : ∀ l, a' ≤ q₀ + (ζ l - q₀) ∧ q₀ + (ζ l - q₀) ≤ b' := fun l => by
    have := hζm l
    constructor <;> linarith [this.1, this.2]
  have hfac1 : ∀ c ∈ Icc (0 : ℝ) 1, ∀ l q, 0 < 1 + c * (ζ l - q₀) * deriv β q := fun c hc l q =>
    hβd _ (hD l).1 (hD l).2 c hc q
  have hfac2 : ∀ c ∈ Icc (0 : ℝ) 1, ∀ l, min 1 r ≤ 1 - c + c * g l := by
    intro c hc l
    have h1 := hg l
    have h2 : (1 - c) * min 1 r ≤ 1 - c := by
      nlinarith [min_le_left 1 r, hc.2]
    have h3 : c * min 1 r ≤ c * g l := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h1) hc.1
    linarith
  have hr0 : 0 < min 1 r := lt_min one_pos hr
  have hdet := det_planeMap (q₀ := q₀) hβ hζ hX hXg
  -- the two one-dimensional maps
  have hq_mono : ∀ c ∈ Icc (0 : ℝ) 1, ∀ l, StrictMono fun q => q + c * (ζ l - q₀) * β q := by
    intro c hc l
    refine strictMono_of_hasDerivAt_pos (f' := fun q => 1 + c * (ζ l - q₀) * deriv β q) (fun q => ?_) fun q => hfac1 c hc l q
    exact (hasDerivAt_id' q).fun_add (((hβ.differentiable (by simp) q).hasDerivAt).const_mul _)
  have hl_mono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun l => (1 - c) * l + c * X l := by
    intro c hc
    refine strictMono_of_hasDerivAt_pos (f' := fun l => 1 - c + c * g l) (fun l => ?_) fun l => hr0.trans_le (hfac2 c hc l)
    simpa using ((hasDerivAt_id' l).const_mul (1 - c)).fun_add ((hXg l).const_mul c)
  have hq_bij : ∀ c ∈ Icc (0 : ℝ) 1, ∀ l, Function.Bijective fun q => q + c * (ζ l - q₀) * β q := by
    intro c hc l
    refine bijective_of_near_id (continuous_id.add (continuous_const.mul hβ.continuous)) (hq_mono c hc l)
      (C := |c * (ζ l - q₀)|) fun q => ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hβ1 q).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ1 q).2
  have hl_bij : ∀ c ∈ Icc (0 : ℝ) 1, Function.Bijective fun l => (1 - c) * l + c * X l := by
    intro c hc
    have hper : Function.Periodic (fun l => X l - l) L := fun l => by simp only [hXp]; ring
    have hcont : Continuous fun l => X l - l := hX.continuous.sub continuous_id
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hcont.continuousOn
    refine bijective_of_near_id ((continuous_const.mul continuous_id).add (continuous_const.mul hX.continuous))
      (hl_mono c hc) (C := C) fun l => ?_
    obtain ⟨y, hy, hyl⟩ := hper.exists_mem_Ico₀ hL l
    have h1 : |X l - l| ≤ C := by
      rw [show X l - l = X y - y from hyl]
      exact hC y (Ico_subset_Icc_self hy)
    rw [show (1 - c) * l + c * X l - l = c * (X l - l) by ring, abs_mul, abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans h1
  refine
    { contDiff := contDiff_planeMap hβ hζ hX
      bijective := fun c hc => ⟨?_, ?_⟩
      det_pos := fun c hc u => ?_
      zero := fun u => ?_
      contDiff_jacobian := hJ
      jacobian_pos := fun l => hm.trans_le (hJm l).1
      strip := fun c hc u => ?_
      periodic := fun c hc u => ?_
      periodic_jacobian := fun _ => hJp
      factor_le := ?_
      edge := fun h => absurd h (by simp) }
  · rintro ⟨q, l⟩ ⟨q', l'⟩ h
    have h1 : l = l' := (hl_bij c hc).1 (congrArg Prod.snd h)
    subst h1
    have h2 : q = q' := (hq_bij c hc l).1 (congrArg Prod.fst h)
    rw [h2]
  · rintro ⟨q', l'⟩
    obtain ⟨l, hl⟩ := (hl_bij c hc).2 l'
    obtain ⟨q, hq⟩ := (hq_bij c hc l).2 q'
    exact ⟨(q, l), Prod.ext hq hl⟩
  · rw [hdet]
    exact mul_pos (hfac1 c hc _ _) (hr0.trans_le (hfac2 c hc _))
  · simp [planeMap]
  · have h0 := (hq_mono c hc u.2).le_iff_le (a := 0) (b := u.1)
    have h1 := (hq_mono c hc u.2).le_iff_le (a := u.1) (b := H)
    simp only [hβ0 0 (Or.inl ha), hβ0 H (Or.inr hbH), mul_zero, add_zero] at h0 h1
    exact and_congr h0 h1
  · simp only [planeMap, planePeriod, Bool.false_eq_true, ite_false, Prod.fst_add, Prod.snd_add, add_zero, hζp, hXp,
      Prod.mk_add_mk, Prod.mk.injEq, true_and]
    ring
  · have hc1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => 1 + p.1 * p.2.1 * deriv β p.2.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (a' - q₀) (b' - q₀) ×ˢ Icc a b) := by
      have h1 : Continuous (deriv β) := hβ.continuous_deriv (by simp)
      fun_prop
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (a' - q₀) (b' - q₀) ×ˢ Icc a b) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (a' - q₀) (b' - q₀) ×ˢ Icc a b).Nonempty :=
      ⟨(0, ζ 0 - q₀, a), ⟨by simp, ⟨by linarith [(hζm 0).1], by linarith [(hζm 0).2]⟩, ⟨le_rfl, hab.le⟩⟩⟩
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc1
    set δ : ℝ := 1 + p.1 * p.2.1 * deriv β p.2.2 with hδ
    have hδ0 : 0 < δ := hβd p.2.1 (by linarith [hp.2.1.1]) (by linarith [hp.2.1.2]) p.1 hp.1 p.2.2
    have hfac : ∀ c ∈ Icc (0 : ℝ) 1, ∀ l q, min 1 δ ≤ 1 + c * (ζ l - q₀) * deriv β q := by
      intro c hc l q
      by_cases hq : q ∈ Icc a b
      · refine (min_le_right _ _).trans ?_
        exact isMinOn_iff.1 hmin (c, ζ l - q₀, q) ⟨hc, ⟨by linarith [(hζm l).1], by linarith [(hζm l).2]⟩, hq⟩
      · have h1 : β =ᶠ[𝓝 q] fun _ => 0 := by
          have h2 : (Icc a b)ᶜ ∈ 𝓝 q := isClosed_Icc.isOpen_compl.mem_nhds hq
          filter_upwards [h2] with y hy
          refine hβ0 y ?_
          by_contra h3
          push Not at h3
          exact hy ⟨h3.1.le, h3.2.le⟩
        rw [h1.deriv_eq]
        simp
    have hδ1 : 0 < min 1 δ := lt_min one_pos hδ0
    refine ⟨max 1 M / (min 1 δ * min 1 r), fun c hc u => ?_⟩
    rw [hdet, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hδ1 hr0)]
    have h1 : 1 + c * (J u.2 - 1) ≤ max 1 M := by
      have h2 : J u.2 ≤ max 1 M := (hJm u.2).2.trans (le_max_right _ _)
      have h3 : 1 ≤ max 1 M := le_max_left _ _
      nlinarith [hc.1, hc.2, mul_nonneg hc.1 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 h3)]
    have h2 : min 1 δ * min 1 r ≤ (1 + c * (ζ u.2 - q₀) * deriv β u.1) * (1 - c + c * g u.2) :=
      mul_le_mul (hfac c hc _ _) (hfac2 c hc _) hr0.le (hfac1 c hc _ _).le
    exact mul_le_mul h1 h2 (mul_pos hδ1 hr0).le (zero_le_one.trans (le_max_left _ _))

theorem planeMap_one (hβ : β q₀ = 1) (l : ℝ) : planeMap q₀ β ζ X 1 (q₀, l) = (ζ l, X l) := by
  simp [planeMap, hβ]

end maps

/-- A piecewise smooth function is differentiable with a bounded derivative except on a countable set. -/
theorem exists_countable_of_piecewiseSmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → F}
    (h : PiecewiseSmooth T f) : ∃ S : Set ℝ, S.Countable ∧ ∃ C : ℝ, ∀ t ∈ Icc 0 T, t ∉ S →
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C := by
  have key : ∀ (t : ℝ) (s : Set ℝ), IsOpen s → (∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ ∀ᶠ r in 𝓝[s] t, f r = g r) →
      ∃ C, ∀ᶠ r in 𝓝[s] t, DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ C := by
    rintro t s hs ⟨g, hg, h⟩
    refine ⟨‖deriv g t‖ + 1, ?_⟩
    have h1 : ∀ᶠ r in 𝓝 t, ‖deriv g r‖ < ‖deriv g t‖ + 1 :=
      ((hg.continuous_deriv (by simp)).norm.tendsto t).eventually_lt_const (by linarith)
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds]
      with r h2 h3 h4
    rw [hs.nhdsWithin_eq h3] at h2
    have h5 : f =ᶠ[𝓝 r] g := h2
    exact ⟨((hg.differentiable (by simp)) r).congr_of_eventuallyEq h5, by rw [h5.deriv_eq]; exact h4.le⟩
  refine isCompact_Icc.induction_on (s := Icc (0 : ℝ) T) (p := fun s => ∃ S : Set ℝ, S.Countable ∧ ∃ C : ℝ, ∀ t ∈ s,
    t ∉ S → DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C) ⟨∅, countable_empty, 0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨S, hS, C, hC⟩
    exact ⟨S, hS, C, fun r hr => hC r (hst hr)⟩
  · rintro s t ⟨S, hS, C, hC⟩ ⟨S', hS', C', hC'⟩
    refine ⟨S ∪ S', hS.union hS', max C C', ?_⟩
    rintro r (hr | hr) hrS
    · have h1 := hC r hr fun h => hrS (Or.inl h)
      exact ⟨h1.1, h1.2.trans (le_max_left _ _)⟩
    · have h1 := hC' r hr fun h => hrS (Or.inr h)
      exact ⟨h1.1, h1.2.trans (le_max_right _ _)⟩
  · intro t ht
    have hR : ∃ C, ∀ᶠ r in 𝓝[>] t, r ∈ Icc 0 T → DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ C := by
      rcases ht.2.lt_or_eq with h1 | h1
      · obtain ⟨C, hC⟩ := key t (Ioi t) isOpen_Ioi (h.1 t ⟨ht.1, h1⟩)
        exact ⟨C, hC.mono fun r hr _ => hr⟩
      · refine ⟨0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr hr'
        exact absurd hr'.2 (by rw [← h1]; exact not_le.2 hr)
    have hL : ∃ C, ∀ᶠ r in 𝓝[<] t, r ∈ Icc 0 T → DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ C := by
      rcases ht.1.lt_or_eq with h1 | h1
      · obtain ⟨C, hC⟩ := key t (Iio t) isOpen_Iio (h.2 t ⟨h1, ht.2⟩)
        exact ⟨C, hC.mono fun r hr _ => hr⟩
      · refine ⟨0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr hr'
        exact absurd hr'.1 (by rw [h1]; exact not_le.2 hr)
    obtain ⟨C, hC⟩ := hR
    obtain ⟨C', hC'⟩ := hL
    have h1 : ∀ᶠ r in 𝓝[≠] t, r ∈ Icc 0 T → DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ max C C' := by
      rw [← nhdsLT_sup_nhdsGT, eventually_sup]
      exact ⟨hC'.mono fun r hr hr' => ⟨(hr hr').1, (hr hr').2.trans (le_max_right _ _)⟩,
        hC.mono fun r hr hr' => ⟨(hr hr').1, (hr hr').2.trans (le_max_left _ _)⟩⟩
    rw [eventually_nhdsWithin_iff] at h1
    refine ⟨{r | r ∈ ({t}ᶜ : Set ℝ) → r ∈ Icc 0 T → DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ max C C'} ∩ Icc 0 T,
      inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin, {t}, countable_singleton t, max C C', ?_⟩
    exact fun r hr hrt => hr.1 hrt hr.2

/-- A continuous function with a bounded derivative off a countable set is the integral of its derivative. -/
theorem integral_eq_sub {T C : ℝ} {f f' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, t ∉ S → HasDerivAt f (f' t) t) (hm : Measurable f') (hb : ∀ t, |f' t| ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) : ∫ t in a..b, f' t = f b - f a := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le f f' hab hS (hf.mono (Icc_subset_Icc ha hbT))
    (fun t ht => hd t ⟨ha.trans ht.1.1.le, ht.1.2.le.trans hbT⟩ ht.2) ?_
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) hm.aestronglyMeasurable (ae_of_all _ hb)

theorem abs_sub_le_of_deriv {T C : ℝ} {f f' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, t ∉ S → HasDerivAt f (f' t) t) (hm : Measurable f') (hb : ∀ t, |f' t| ≤ C)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) : |f b - f a| ≤ C * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb' ha (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm b a]
  rw [← integral_eq_sub hS hf hd hm hb ha.1 hab hb'.2]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := f') fun t _ => hb t

/-- The periodic extension of a Lipschitz function with equal values at the ends. -/
theorem lipschitzWith_fract {f : ℝ → ℝ} {K : ℝ≥0} (hf : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |f b - f a| ≤ K * |b - a|)
    (h01 : f 0 = f 1) : LipschitzWith K fun l => f (Int.fract l) := by
  have key : ∀ x y : ℝ, x ≤ y → |f (Int.fract y) - f (Int.fract x)| ≤ K * (y - x) := by
    intro x y hxy
    have hx := Int.fract_nonneg x
    have hx' := (Int.fract_lt_one x).le
    have hy := Int.fract_nonneg y
    have hy' := (Int.fract_lt_one y).le
    have hK : (0 : ℝ) ≤ K := K.2
    have ex := Int.floor_add_fract x
    have ey := Int.floor_add_fract y
    rcases (Int.floor_le_floor hxy).eq_or_lt with h | h
    · have h1 := hf _ ⟨hx, hx'⟩ _ ⟨hy, hy'⟩
      have h2 : Int.fract y - Int.fract x = y - x := by
        rw [Int.fract, Int.fract, h]; ring
      rwa [h2, abs_of_nonneg (sub_nonneg.2 hxy)] at h1
    · have h1 := hf 0 (by simp) _ ⟨hy, hy'⟩
      have h2 := hf _ ⟨hx, hx'⟩ 1 (by simp)
      rw [sub_zero, abs_of_nonneg hy] at h1
      rw [abs_of_nonneg (sub_nonneg.2 hx')] at h2
      have h3 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
      have h4 : |f (Int.fract y) - f (Int.fract x)| ≤ |f (Int.fract y) - f 0| + |f 1 - f (Int.fract x)| := by
        rw [h01]
        exact abs_sub_le _ _ _
      have h5 : K * (Int.fract y + (1 - Int.fract x)) ≤ K * (y - x) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
    exact key x y h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key y x h

/-- The integral of a periodic function over a period, in the time along a line that starts at `x₀`. -/
theorem integral_period {f : ℝ → ℝ} {L x₀ b₀ T : ℝ} (hL : 0 < L) (hf : ∀ l, f (l + L) = f l) (hb : 0 < b₀)
    (hT : b₀ * T = L) : ∫ l in Icc 0 L, f l = b₀ * ∫ t in Icc 0 T, f (x₀ + b₀ * t) := by
  have hT0 : 0 ≤ T := (pos_of_mul_pos_right (hT ▸ hL) hb.le).le
  rw [integral_Icc_eq_integral_Ioc (y := T), ← intervalIntegral.integral_of_le hT0]
  have h1 := (show Function.Periodic f L from hf).intervalIntegral_add_eq 0 x₀
  rw [zero_add, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at h1
  rw [h1, intervalIntegral.integral_comp_add_mul f hb.ne' x₀, hT, mul_zero, add_zero, smul_eq_mul,
    mul_inv_cancel_left₀ hb.ne']

/-- A piecewise smooth function agrees almost everywhere on its interval with a measurable one. -/
theorem exists_measurable_of_piecewiseSmooth {T m M : ℝ} {f : ℝ → ℝ} (h : PiecewiseSmooth T f)
    (hb : ∀ t ∈ Icc 0 T, m ≤ f t ∧ f t ≤ M) (hT : 0 < T) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, g t ∈ Icc m M) ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), g t = f t := by
  obtain ⟨S, hS, C, hC⟩ := exists_countable_of_piecewiseSmooth h
  have hmM : m ≤ M := (hb 0 ⟨le_rfl, hT.le⟩).1.trans (hb 0 ⟨le_rfl, hT.le⟩).2
  have h1 : ContinuousOn f (Icc 0 T \ S) := fun t ht =>
    (hC t ht.1 ht.2).1.continuousAt.continuousWithinAt
  have h2 : AEStronglyMeasurable f (volume.restrict (Icc 0 T)) := by
    have h3 := h1.aestronglyMeasurable (μ := volume) (measurableSet_Icc.diff hS.measurableSet)
    have h4 : (Icc 0 T \ S : Set ℝ) =ᵐ[volume] Icc 0 T := sdiff_null_ae_eq_self (hS.measure_zero _)
    rwa [Measure.restrict_congr_set h4] at h3
  refine ⟨fun t => max m (min M (h2.aemeasurable.mk f t)),
    measurable_const.max (measurable_const.min h2.aemeasurable.measurable_mk),
    fun t => ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩, ?_⟩
  filter_upwards [h2.aemeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with t h3 h4
  rw [← h3, min_eq_right (hb t h4).2, max_eq_right (hb t h4).1]

section line

variable {P : Plasma} {L₀ L₁ H : ℝ}

theorem trace_eq (A : Space →L[ℝ] Space) : LinearMap.trace ℝ Space A =
    ∑ i : Fin 3, A (EuclideanSpace.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.trace]
  simp [LinearMap.toMatrix_apply]

theorem hasDerivAt_component {f : ℝ → Space} {f' : Space} {t : ℝ} (h : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (f' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivWithinAt_component {f : ℝ → Space} {f' : Space} {t : ℝ} {s : Set ℝ} (h : HasDerivWithinAt f f' s t)
    (i : Fin 3) : HasDerivWithinAt (fun s => f s i) (f' i) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

theorem mem_carrier_iff (hF : P.IsHorizontal L₀ L₁ H) {a : Space} : a ∈ P.region.carrier ↔ a 2 ∈ Icc 0 H := by
  rw [hF.region_eq]
  exact Iff.rfl

theorem mem_periods (hF : P.IsHorizontal L₀ L₁ H) : !₂[L₀, 0, 0] ∈ P.region.periods := by
  rw [hF.region_eq, mem_layer_periods]
  exact ⟨1, 0, by simp⟩

/-- The derivative of the field at a point, in the direction of an axis. -/
theorem hasDerivAt_field (hP : P.IsEquilibrium) {a : Space} (ha : a ∈ P.region.carrier) (i k : Fin 3) :
    HasDerivAt (fun t : ℝ => P.field (a + t • EuclideanSpace.single i 1) k)
      (fderiv ℝ P.field a (EuclideanSpace.single i 1) k) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t • (EuclideanSpace.single i 1 : Space)) (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1 : Space)).const_add a
  have h2 : HasFDerivAt P.field (fderiv ℝ P.field a) (a + (0 : ℝ) • (EuclideanSpace.single i 1 : Space)) := by
    rw [zero_smul, add_zero]
    exact (hP.smooth_field.differentiableAt ha).hasFDerivAt
  exact hasDerivAt_component (h2.comp_hasDerivAt (0 : ℝ) h1) k

/-- The strength of a horizontal field does not change along the field. -/
theorem fderiv_strength (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hH : 0 < H) {a : Space}
    (ha : a ∈ P.region.carrier) : fderiv ℝ P.field a (EuclideanSpace.single 0 1) 0 = 0 := by
  have key : ∀ (i : Fin 3) (u v : ℝ), u < v → (0 : ℝ) ∈ Icc u v →
      (∀ t ∈ Icc u v, P.field (a + t • EuclideanSpace.single i 1) i = 0) →
      fderiv ℝ P.field a (EuclideanSpace.single i 1) i = 0 := by
    intro i u v huv h0 h
    have h1 := (hasDerivAt_field hP ha i i).hasDerivWithinAt (s := Icc u v)
    have h2 : HasDerivWithinAt (fun t : ℝ => P.field (a + t • EuclideanSpace.single i 1) i) 0 (Icc u v) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc u v) (0 : ℝ)).congr h (h 0 h0)
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc huv 0 h0) h1 h2
  have ha' := (mem_carrier_iff hF).1 ha
  have h1 : fderiv ℝ P.field a (EuclideanSpace.single 1 1) 1 = 0 := by
    refine key 1 0 1 one_pos (by simp) fun t _ => (hF.field_eq _ ?_).2.1
    rw [mem_carrier_iff hF]
    simpa using ha'
  have h2 : fderiv ℝ P.field a (EuclideanSpace.single 2 1) 2 = 0 := by
    refine key 2 (-a 2) (H - a 2) (by linarith) ⟨by linarith [ha'.1], by linarith [ha'.2]⟩ fun t ht =>
      (hF.field_eq _ ?_).2.2
    rw [mem_carrier_iff hF]
    rw [show (a + t • (EuclideanSpace.single 2 1 : Space)) 2 = a 2 + t by simp]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := hP.divergence_free a ha
  rw [trace_eq, Fin.sum_univ_three, h1, h2] at h3
  simpa using h3

theorem strength_eq (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hH : 0 < H) {a b : Space}
    (ha : a ∈ P.region.carrier) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : P.field a 0 = P.field b 0 := by
  have h3 : ∀ s : ℝ, a + s • EuclideanSpace.single 0 1 ∈ P.region.carrier := by
    intro s
    rw [mem_carrier_iff hF] at ha ⊢
    simpa using ha
  have h4 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => P.field (a + t • EuclideanSpace.single 0 1) 0) 0 s := by
    intro s
    have h5 := hasDerivAt_field hP (h3 s) 0 0
    rw [fderiv_strength hP hF hH (h3 s)] at h5
    have h7 : HasDerivAt (fun t : ℝ => P.field (a + s • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 0 1) 0) 0
        (s - s) := by rwa [sub_self]
    have h8 := h7.comp_sub_const s s
    refine h8.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have h5 := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt) (fun s => (h4 s).deriv) 0 (b 0 - a 0)
  have h6 : a + (b 0 - a 0) • EuclideanSpace.single 0 1 = b := by
    ext i
    fin_cases i
    · simp
    · simpa using h1
    · simpa using h2
  simp only [zero_smul, add_zero] at h5
  rw [h5, h6]

theorem eq_of_deriv_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, f t = f 0 :=
  constant_of_derivWithin_zero (fun t ht => (h t ht).differentiableWithinAt) fun t ht =>
    (h t (Ico_subset_Icc_self ht)).derivWithin (uniqueDiffOn_Icc hT t (Ico_subset_Icc_self ht))

/-- A line of a horizontal field is straight, is run through with constant speed, and closes after one period. -/
theorem line_eq (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (h₀ : 0 < L₀) (hH : 0 < H) {c : ℝ → Space} {T : ℝ}
    (hc : P.IsLine c T) : ∃ b₀ > 0, b₀ * T = L₀ ∧ c T - c 0 = !₂[L₀, 0, 0] ∧
      ∀ t ∈ Icc 0 T, c t = !₂[c 0 0 + b₀ * t, c 0 1, c 0 2] ∧ P.field (c t) 0 = b₀ := by
  have hT := hc.pos
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hd : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => c s i) (P.field (c t) i) (Icc 0 T) t := fun i t ht =>
    hasDerivWithinAt_component (hc.hasDerivWithinAt t ht) i
  have h1 : ∀ t ∈ Icc 0 T, c t 1 = c 0 1 := eq_of_deriv_zero hT fun t ht => by
    have := hd 1 t ht
    rwa [(hF.field_eq _ (hc.mem t ht)).2.1] at this
  have h2 : ∀ t ∈ Icc 0 T, c t 2 = c 0 2 := eq_of_deriv_zero hT fun t ht => by
    have := hd 2 t ht
    rwa [(hF.field_eq _ (hc.mem t ht)).2.2] at this
  have h3 : ∀ t ∈ Icc 0 T, P.field (c t) 0 = P.field (c 0) 0 := fun t ht =>
    strength_eq hP hF hH (hc.mem t ht) (h1 t ht) (h2 t ht)
  have hb : 0 < P.field (c 0) 0 := (hF.field_eq _ (hc.mem 0 h0)).1
  set b₀ := P.field (c 0) 0 with hb₀
  have h4 : ∀ t ∈ Icc 0 T, c t 0 = c 0 0 + b₀ * t := by
    intro t ht
    have h5 := eq_of_deriv_zero (f := fun s => c s 0 - b₀ * s) hT (fun s hs => by
      have h6 := (hd 0 s hs).sub ((hasDerivWithinAt_id s (Icc 0 T)).const_mul b₀)
      rw [h3 s hs, mul_one, sub_self] at h6
      exact h6) t ht
    simp only [mul_zero, sub_zero] at h5
    linarith
  have h5 : ∀ t ∈ Icc 0 T, c t = !₂[c 0 0 + b₀ * t, c 0 1, c 0 2] := by
    intro t ht
    ext i
    fin_cases i
    · simpa using h4 t ht
    · simpa using h1 t ht
    · simpa using h2 t ht
  have h6 : ∀ t ∈ Icc 0 T, c t - c 0 = !₂[b₀ * t, 0, 0] := by
    intro t ht
    ext i
    fin_cases i
    · simp [h4 t ht]
    · simp [h1 t ht]
    · simp [h2 t ht]
  have hheld : P.region.held = ∅ := by rw [hF.region_eq]; rfl
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h7 : b₀ * T = L₀ := by
    rcases hc.ends with ⟨h, -⟩ | ⟨-, h, h'⟩
    · rw [hheld] at h
      exact absurd h (notMem_empty _)
    · rw [h6 T hTT, hF.region_eq, mem_layer_periods] at h
      obtain ⟨m, n, hmn⟩ := h
      have h8 : b₀ * T = m * L₀ := by simpa using congrArg (fun a : Space => a 0) hmn
      have h9 : (0 : ℝ) < m := by
        have : 0 < (m : ℝ) * L₀ := h8 ▸ mul_pos hb hT
        exact pos_of_mul_pos_left this h₀.le
      have h10 : (1 : ℝ) ≤ m := by
        have : (0 : ℤ) < m := by exact_mod_cast h9
        exact_mod_cast this
      have h11 : L₀ ≤ b₀ * T := by rw [h8]; nlinarith
      rcases h11.eq_or_lt with h12 | h12
      · exact h12.symm
      · exfalso
        have h13 : L₀ / b₀ ∈ Ioo 0 T := ⟨div_pos h₀ hb, by rwa [div_lt_iff₀ hb, mul_comm]⟩
        refine h' _ h13 ?_
        rw [h6 _ (Ioo_subset_Icc_self h13), mul_div_cancel₀ _ hb.ne']
        exact mem_periods hF
  refine ⟨b₀, hb, h7, ?_, fun t ht => ⟨h5 t ht, h3 t ht⟩⟩
  rw [h6 T hTT, h7]

end line

/-! ### The integrand -/

section integrand

variable {P : Plasma} {L₀ L₁ H y₀ m : ℝ}

/-- The nearest point of `[0, H]`. -/
noncomputable def clamp (H z : ℝ) : ℝ := max 0 (min H z)

theorem clamp_mem (hH : 0 < H) (z : ℝ) : clamp H z ∈ Icc 0 H :=
  ⟨le_max_left _ _, max_le hH.le (min_le_left _ _)⟩

theorem clamp_eq {z : ℝ} (hz : z ∈ Icc 0 H) : clamp H z = z := by
  rw [clamp, min_eq_right hz.2, max_eq_right hz.1]

theorem continuous_clamp : Continuous (clamp H) := continuous_const.max (continuous_const.min continuous_id)

/-- The function `w` in the variables of the line: the curve has the height `z` and the velocity `(v, w)`. -/
noncomputable def integrand (P : Plasma) (H y₀ m : ℝ) (p : Vars) : ℝ :=
  P.w !₂[p.1, y₀, clamp H p.2.1] !₂[0, y₀, clamp H p.2.2.1]
    (P.field !₂[p.1, y₀, clamp H p.2.1] 0 • !₂[p.2.2.2.1, 0, p.2.2.2.2.1]) (max m p.2.2.2.2.2)

theorem continuous_integrand (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hH : 0 < H) (hm : 0 < m) :
    Continuous (integrand P H y₀ m) := by
  have hvec : ∀ f g h : Vars → ℝ, Continuous f → Continuous g → Continuous h →
      Continuous fun p => (!₂[f p, g p, h p] : Space) := by
    intro f g h hf hg hh
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  have hz : Continuous fun p : Vars => clamp H p.2.1 := continuous_clamp.comp (by fun_prop)
  have hz' : Continuous fun p : Vars => clamp H p.2.2.1 := continuous_clamp.comp (by fun_prop)
  have ha := hvec (fun p => p.1) (fun _ => y₀) (fun p => clamp H p.2.1) (by fun_prop) continuous_const hz
  have hx := hvec (fun _ => 0) (fun _ => y₀) (fun p => clamp H p.2.2.1) continuous_const continuous_const hz'
  have ham : ∀ p : Vars, (!₂[p.1, y₀, clamp H p.2.1] : Space) ∈ P.region.carrier := fun p => by
    rw [mem_carrier_iff hF]
    exact clamp_mem hH _
  have hxm : ∀ p : Vars, (!₂[0, y₀, clamp H p.2.2.1] : Space) ∈ P.region.carrier := fun p => by
    rw [mem_carrier_iff hF]
    exact clamp_mem hH _
  have hJ : Continuous fun p : Vars => max m p.2.2.2.2.2 := continuous_const.max (by fun_prop)
  have hJ0 : ∀ p : Vars, 0 < max m p.2.2.2.2.2 := fun p => hm.trans_le (le_max_left _ _)
  have hρ := hP.smooth_density.continuousOn.comp_continuous ha ham
  have hs := hP.smooth_entropy.continuousOn.comp_continuous ha ham
  have hΦa := hP.smooth_potential.continuousOn.comp_continuous ha ham
  have hΦx := hP.smooth_potential.continuousOn.comp_continuous hx hxm
  have hB := hP.smooth_field.continuousOn.comp_continuous ha ham
  have hQa := hP.toIsBalanced.continuousOn_totalPressure.comp_continuous ha ham
  have hQx := hP.toIsBalanced.continuousOn_totalPressure.comp_continuous hx hxm
  have hρ0 : ∀ p : Vars, 0 < P.density !₂[p.1, y₀, clamp H p.2.1] := fun p => hP.density_pos _ (ham p)
  have hgas : ∀ f : Vars → ℝ, Continuous f → (∀ p, 0 < f p) →
      Continuous fun p : Vars => P.gas.energy (f p / P.density !₂[p.1, y₀, clamp H p.2.1])
        (P.entropy !₂[p.1, y₀, clamp H p.2.1]) := by
    intro f hf hf0
    exact hP.gas_regular.contDiffOn.continuousOn.comp_continuous
      (f := fun p : Vars => (f p / P.density !₂[p.1, y₀, clamp H p.2.1], P.entropy !₂[p.1, y₀, clamp H p.2.1]))
      ((hf.div hρ fun p => (hρ0 p).ne').prodMk hs) fun p => ⟨div_pos (hf0 p) (hρ0 p), mem_univ _⟩
  have hv : Continuous fun p : Vars => P.field !₂[p.1, y₀, clamp H p.2.1] 0 •
      (!₂[p.2.2.2.1, 0, p.2.2.2.2.1] : Space) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp hB).smul
      (hvec (fun p => p.2.2.2.1) (fun _ => 0) (fun p => p.2.2.2.2.1) (by fun_prop) continuous_const (by fun_prop))
  exact ((((hρ.mul ((hgas _ hJ hJ0).sub (hgas _ continuous_const fun _ => one_pos))).add (hρ.mul (hΦx.sub hΦa))).add
    ((((hv.norm.pow 2).div hJ fun p => (hJ0 p).ne').sub (hB.norm.pow 2)).div_const 2)).add (hQx.mul hJ)).sub hQa

theorem w_mono {a x v v' : Space} {J : ℝ} (hJ : 0 < J) (h : ‖v‖ ^ 2 ≤ ‖v'‖ ^ 2) : P.w a x v J ≤ P.w a x v' J := by
  have := div_le_div_of_nonneg_right h hJ.le
  unfold Plasma.w
  linarith

/-- The function `w` depends on the place of the curve through its height only. -/
theorem w_congr (hF : P.IsHorizontal L₀ L₁ H) {a x x' v : Space} {J : ℝ} (hx : x ∈ P.region.carrier)
    (hx' : x' ∈ P.region.carrier) (h : x 2 = x' 2) : P.w a x v J = P.w a x' v J := by
  unfold Plasma.w
  rw [hF.potential x hx x' hx' h, hF.totalPressure x hx x' hx' h]

theorem norm_velocity (b v w : ℝ) : ‖b • (!₂[v, 0, w] : Space)‖ ^ 2 = b ^ 2 * (v ^ 2 + w ^ 2) := by
  rw [norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem integrand_mono (hm : 0 < m) (l z₀ z v v' w j : ℝ) (h : |v'| ≤ |v|) :
    integrand P H y₀ m (l, z₀, z, v', w, j) ≤ integrand P H y₀ m (l, z₀, z, v, w, j) := by
  refine w_mono (hm.trans_le (le_max_left _ _)) ?_
  simp only [norm_velocity]
  have h1 : v' ^ 2 ≤ v ^ 2 := sq_le_sq.2 h
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem integrand_periodic (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hH : 0 < H) (l z₀ z v w j : ℝ) :
    integrand P H y₀ m (l + L₀, z₀, z, v, w, j) = integrand P H y₀ m (l, z₀, z, v, w, j) := by
  have h1 : (!₂[l + L₀, y₀, clamp H z₀] : Space) = !₂[l, y₀, clamp H z₀] + !₂[L₀, 0, 0] := by
    ext i
    fin_cases i <;> simp
  have h2 : (!₂[l, y₀, clamp H z₀] : Space) ∈ P.region.carrier := by
    rw [mem_carrier_iff hF]
    exact clamp_mem hH _
  obtain ⟨h3, h4, h5, h6, h7⟩ := hP.periodic _ h2 _ (mem_periods hF)
  simp only [integrand, Plasma.w, Plasma.totalPressure, h1, h3, h4, h5, h6, h7]

/-- The integrand is a lower bound for the function `w` along a curve. -/
theorem integrand_le (hF : P.IsHorizontal L₀ L₁ H) {l z₀ b₀ J : ℝ} {x v : Space} (hz₀ : z₀ ∈ Icc 0 H)
    (hb₀ : 0 < b₀) (hb : P.field !₂[l, y₀, z₀] 0 = b₀) (hx : x ∈ P.region.carrier) (hm : 0 < m) (hJ : m ≤ J) :
    integrand P H y₀ m (l, z₀, x 2, v 0 / b₀, v 2 / b₀, J) ≤ P.w !₂[l, y₀, z₀] x v J := by
  have hx' := (mem_carrier_iff hF).1 hx
  simp only [integrand, clamp_eq hz₀, clamp_eq hx', max_eq_right hJ, hb]
  rw [w_congr hF (x := !₂[0, y₀, x 2]) (x' := x) ((mem_carrier_iff hF).2 hx') hx rfl]
  refine w_mono (hm.trans_le hJ) ?_
  rw [norm_velocity, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : b₀ ^ 2 * ((v 0 / b₀) ^ 2 + (v 2 / b₀) ^ 2) = v 0 ^ 2 + v 2 ^ 2 := by
    field_simp
  rw [h1]
  nlinarith [sq_nonneg (v 1)]

/-- The energy density of the lines under plane maps in terms of the integrand. -/
theorem planeW_eq (hF : P.IsHorizontal L₀ L₁ H) {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {J : ℝ → ℝ} {q₀ l z X v w : ℝ}
    (hq₀ : q₀ ∈ Icc 0 H) (hz : z ∈ Icc 0 H) (hJ : m ≤ J l) (h1 : Ψ 1 (q₀, l) = (z, X))
    (h2 : fderiv ℝ (Ψ 1) (q₀, l) (0, 1) = (w, v)) :
    planeW P false y₀ Ψ J 1 (q₀, l) = integrand P H y₀ m (l, q₀, z, v, w, J l) := by
  have h3 : ∀ q' l' : ℝ, place false y₀ ((q', l'), 0) = !₂[l', y₀, q'] := by
    intro q' l'
    ext i
    fin_cases i <;> simp [place, axes]
  have h4 : ∀ b : ℝ, axes false (b • ((w, v), (0 : ℝ))) = b • (!₂[v, 0, w] : Space) := by
    intro b
    ext i
    fin_cases i <;> simp [axes]
  have h5 : (1 : ℝ) + 1 * (J l - 1) = J l := by ring
  simp only [planeW, integrand, h1, h2, h3, clamp_eq hq₀, clamp_eq hz, max_eq_right hJ, h5, h4, Plasma.strength,
    Bool.false_eq_true, ite_false]
  exact w_congr hF (x := !₂[X, y₀, z]) (x' := !₂[0, y₀, z]) ((mem_carrier_iff hF).2 hz) ((mem_carrier_iff hF).2 hz) rfl

end integrand

/-! ### From an admitted curve to a family of maps -/

section main

variable {P : Plasma} {L₀ L₁ H : ℝ}

/-- An admitted curve of negative energy in the coordinate along the line, extended periodically. -/
theorem exists_line_data (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (h₀ : 0 < L₀) (hH : 0 < H)
    (hneg : ¬P.LineStable) : ∃ (y₀ z₀ m M C : ℝ) (K : ℝ≥0) (ζ g j : ℝ → ℝ), 0 < m ∧ z₀ ∈ Icc 0 H ∧ LipschitzWith K ζ ∧
      (∀ l, ζ (l + L₀) = ζ l) ∧ (∀ l, ζ l ∈ Icc 0 H) ∧ Measurable g ∧ (∀ l, g (l + L₀) = g l) ∧ (∀ l, |g l| ≤ C) ∧
      ∫ l in Icc 0 L₀, g l = L₀ ∧ Measurable j ∧ (∀ l, j (l + L₀) = j l) ∧ (∀ l, j l ∈ Icc m M) ∧
      ∫ l in Icc 0 L₀, integrand P H y₀ m (l, z₀, ζ l, g l, deriv ζ l, j l) < 0 := by
  unfold Plasma.LineStable at hneg
  push Not at hneg
  obtain ⟨c, T, hc, x, J, hx, hlt⟩ := hneg
  obtain ⟨b₀, hb₀, hbT, hcT, hline⟩ := line_eq hP hF h₀ hH hc
  have hT := hc.pos
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨D, hD, hDm, hD01, hDe⟩ := hx.deform
  have hxm : ∀ t ∈ Icc 0 T, x t ∈ P.region.carrier := fun t ht => by
    rw [← (hD01 t ht).2]
    exact hDm 1 h1I t ht
  have hxc : ContinuousOn x (Icc 0 T) := by
    have h1 : ContinuousOn (fun t => D 1 t) (Icc 0 T) :=
      hD.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨h1I, ht⟩
    exact h1.congr fun t ht => (hD01 t ht).2.symm
  have hxT : x T - x 0 = !₂[L₀, 0, 0] := by
    rw [← (hD01 T hTT).2, ← (hD01 0 h0T).2, (hDe 1 h1I).1, hcT]
  -- the velocity
  obtain ⟨S, hS, C₀, hC₀⟩ := exists_countable_of_piecewiseSmooth hx.smooth_curve
  set C : ℝ := |C₀| with hCdef
  have hC : 0 ≤ C := abs_nonneg _
  let v : Fin 3 → ℝ → ℝ := fun i t => max (-C) (min C (deriv x t i))
  have hvm : ∀ i, Measurable (v i) := fun i => measurable_const.max (measurable_const.min
    ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.measurable.comp (measurable_deriv x)))
  have hvb : ∀ i t, |v i t| ≤ C := fun i t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hvd : ∀ i, ∀ t ∈ Icc 0 T, t ∉ S → v i t = deriv x t i := by
    intro i t ht htS
    have h1 : |deriv x t i| ≤ C :=
      (PiLp.norm_apply_le (deriv x t) i).trans ((hC₀ t ht htS).2.trans (le_abs_self _))
    simp only [v]
    rw [min_eq_right (abs_le.1 h1).2, max_eq_right (abs_le.1 h1).1]
  have hvd' : ∀ i, ∀ t ∈ Icc 0 T, t ∉ S → HasDerivAt (fun s => x s i) (v i t) t := by
    intro i t ht htS
    rw [hvd i t ht htS]
    exact hasDerivAt_component (hC₀ t ht htS).1.hasDerivAt i
  have hxci : ∀ i, ContinuousOn (fun s => x s i) (Icc 0 T) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hxc
  -- the change of volume
  obtain ⟨m, hm, M, hJb⟩ := hx.bounds
  obtain ⟨jm, hjm1, hjm2, hjm3⟩ := exists_measurable_of_piecewiseSmooth hx.smooth_jacobian hJb hT
  -- the time as a function of the coordinate
  set x₀ := c 0 0 with hx₀
  set y₀ := c 0 1 with hy₀
  set z₀ := c 0 2 with hz₀
  have hz₀m : z₀ ∈ Icc 0 H := (mem_carrier_iff hF).1 (hc.mem 0 h0T)
  let θ : ℝ → ℝ := fun l => T * Int.fract ((l - x₀) / L₀)
  have hθp : ∀ l, θ (l + L₀) = θ l := by
    intro l
    simp only [θ]
    rw [show (l + L₀ - x₀) / L₀ = (l - x₀) / L₀ + 1 by field_simp; ring, Int.fract_add_one]
  have hθm : Measurable θ :=
    (measurable_fract.comp ((measurable_id.sub_const x₀).div_const L₀)).const_mul T
  have hθI : ∀ l, θ l ∈ Icc 0 T := fun l =>
    ⟨mul_nonneg hT.le (Int.fract_nonneg _), mul_le_of_le_one_right hT.le (Int.fract_lt_one _).le⟩
  have hθt : ∀ t ∈ Ico 0 T, θ (x₀ + b₀ * t) = t := by
    intro t ht
    have h1 : (x₀ + b₀ * t - x₀) / L₀ = t / T := by
      rw [← hbT, add_sub_cancel_left, mul_div_mul_left _ _ hb₀.ne']
    simp only [θ]
    rw [h1, Int.fract_eq_self.2 ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).2 ht.2⟩, mul_div_cancel₀ _ hT.ne']
  let ζ : ℝ → ℝ := fun l => x (θ l) 2
  let g : ℝ → ℝ := fun l => v 0 (θ l) / b₀
  let j : ℝ → ℝ := fun l => jm (θ l)
  have hζp : ∀ l, ζ (l + L₀) = ζ l := fun l => by simp only [ζ, hθp]
  have hζH : ∀ l, ζ l ∈ Icc 0 H := fun l => (mem_carrier_iff hF).1 (hxm _ (hθI l))
  have hgm : Measurable g := ((hvm 0).comp hθm).div_const b₀
  have hgb : ∀ l, |g l| ≤ C / b₀ := fun l => by
    simp only [g]
    rw [abs_div, abs_of_pos hb₀]
    exact div_le_div_of_nonneg_right (hvb 0 _) hb₀.le
  have hjm : Measurable j := hjm1.comp hθm
  obtain ⟨K, hζK⟩ : ∃ K, LipschitzWith K ζ := by
    have h1 : LipschitzWith ⟨C * T, mul_nonneg hC hT.le⟩ fun l => x (T * Int.fract l) 2 := by
      refine lipschitzWith_fract (f := fun s => x (T * s) 2) (fun a ha b hb => ?_) ?_
      · have h2 : ∀ s ∈ Icc (0 : ℝ) 1, T * s ∈ Icc 0 T := fun s hs =>
          ⟨mul_nonneg hT.le hs.1, mul_le_of_le_one_right hT.le hs.2⟩
        have h3 := abs_sub_le_of_deriv hS (hxci 2) (hvd' 2) (hvm 2) (hvb 2) (h2 a ha) (h2 b hb)
        rw [← mul_sub, abs_mul, abs_of_pos hT, ← mul_assoc] at h3
        exact h3
      · have h2 := congrArg (fun a : Space => a 2) hxT
        simp only [mul_zero, mul_one]
        simp at h2
        linarith
    have h2 : LipschitzWith (Real.toNNReal L₀⁻¹) fun l => (l - x₀) / L₀ := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 h₀).le, ← sub_div, abs_div, abs_of_pos h₀,
        sub_sub_sub_cancel_right, div_eq_inv_mul]
    exact ⟨_, h1.comp h2⟩
  have hdζ : ∀ t ∈ Ioo 0 T, t ∉ S → deriv ζ (x₀ + b₀ * t) = v 2 t / b₀ := by
    intro t ht htS
    have h1 : HasDerivAt (fun l => (l - x₀) / b₀) (1 / b₀) (x₀ + b₀ * t) :=
      ((hasDerivAt_id' _).sub_const x₀).div_const b₀
    have h2 : ∀ s, (x₀ + b₀ * s - x₀) / b₀ = s := fun s => by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb₀.ne']
    have h3 : HasDerivAt (fun s => x s 2) (v 2 t) ((x₀ + b₀ * t - x₀) / b₀) := by
      rw [h2]
      exact hvd' 2 t (Ioo_subset_Icc_self ht) htS
    have h4 := HasDerivAt.comp (x₀ + b₀ * t) h3 h1
    have h5 : ∀ᶠ l in 𝓝 (x₀ + b₀ * t), (l - x₀) / b₀ ∈ Ioo 0 T :=
      h1.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by rw [h2]; exact ht))
    have h6 : HasDerivAt ζ (v 2 t * (1 / b₀)) (x₀ + b₀ * t) := by
      refine h4.congr_of_eventuallyEq (h5.mono fun l hl => ?_)
      simp only [ζ, Function.comp_apply]
      have h7 := hθt _ (Ioo_subset_Ico_self hl)
      rw [mul_div_cancel₀ _ hb₀.ne', add_sub_cancel] at h7
      rw [h7]
    rw [h6.deriv, mul_one_div]
  have hdζp : ∀ l, deriv ζ (l + L₀) = deriv ζ l := by
    intro l
    rw [← deriv_comp_add_const, show (fun l => ζ (l + L₀)) = ζ from funext hζp]
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T ∧ t ∉ S ∧ jm t = J t := by
    have h1 : (S ∪ {0, T}).Countable := hS.union (by simp)
    filter_upwards [hjm3, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (h1.ae_notMem volume)] with t h2 h3 h4
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at h4
    exact ⟨⟨h3.1.lt_of_ne' h4.2.1, h3.2.lt_of_ne h4.2.2⟩, h4.1, h2⟩
  refine ⟨y₀, z₀, m, M, C / b₀, K, ζ, g, j, hm, hz₀m, hζK, hζp, hζH, hgm, fun l => by simp only [g, hθp], hgb, ?_, hjm,
    fun l => by simp only [j, hθp], fun l => hjm2 _, ?_⟩
  · rw [integral_period h₀ (fun l => by simp only [g, hθp]) hb₀ hbT (x₀ := x₀)]
    have h1 : ∫ t in Icc 0 T, g (x₀ + b₀ * t) = ∫ t in Icc 0 T, v 0 t / b₀ := by
      refine integral_congr_ae (hae.mono fun t ht => ?_)
      simp only [g, hθt t (Ioo_subset_Ico_self ht.1)]
    have h2 := integral_eq_sub hS (hxci 0) (hvd' 0) (hvm 0) (hvb 0) le_rfl hT.le le_rfl
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc] at h2
    have h3 := congrArg (fun a : Space => a 0) hxT
    simp at h3
    rw [h1, integral_div, h2, h3, mul_div_cancel₀ _ hb₀.ne']
  · rw [integral_period h₀ (f := fun l => integrand P H y₀ m (l, z₀, ζ l, g l, deriv ζ l, j l)) (fun l => ?_) hb₀ hbT
      (x₀ := x₀)]
    swap
    · simp only [hζp, hdζp, integrand_periodic hP hF hH, g, j, hθp]
    refine mul_neg_of_pos_of_neg hb₀ ?_
    have hlt' : ∫ t in Icc 0 T, P.w (c t) (x t) (deriv x t) (J t) < 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact hlt
    have hint : IntegrableOn (fun t => P.w (c t) (x t) (deriv x t) (J t)) (Icc 0 T) := by
      by_contra h
      rw [integral_undef h] at hlt'
      exact lt_irrefl _ hlt'
    refine lt_of_le_of_lt (integral_mono_ae ?_ hint (hae.mono fun t ht => ?_)) hlt'
    · have hmeas : Measurable fun t : ℝ => x₀ + b₀ * t := (measurable_id.const_mul b₀).const_add x₀
      have hUm : Measurable fun l => ((l, z₀, ζ l, g l, deriv ζ l, j l) : Vars) :=
        measurable_id.prodMk (measurable_const.prodMk (hζK.continuous.measurable.prodMk (hgm.prodMk
          ((measurable_deriv ζ).prodMk hjm))))
      refine integrableOn_comp (continuous_integrand hP hF hH hm) (hUm.comp hmeas)
        (R := max (max (|x₀| + L₀) H) (max (C / b₀) (max K (max (-m) M)))) fun t ht => ?_
      refine norm_vars_le ?_ ?_ ?_ ?_ ?_ ?_
      · have h1 : |b₀ * t| ≤ L₀ := by
          rw [abs_of_nonneg (mul_nonneg hb₀.le ht.1), ← hbT]
          exact mul_le_mul_of_nonneg_left ht.2 hb₀.le
        have h2 : |x₀ + b₀ * t| ≤ |x₀| + L₀ := (abs_add_le _ _).trans (by linarith)
        exact h2.trans (by simp)
      · rw [abs_of_nonneg hz₀m.1]; exact hz₀m.2.trans (by simp)
      · rw [abs_of_nonneg (hζH _).1]; exact (hζH _).2.trans (by simp)
      · exact (hgb _).trans (by simp)
      · have h1 : |deriv ζ (x₀ + b₀ * t)| ≤ K := by
          simpa using norm_deriv_le_of_lipschitz (x₀ := x₀ + b₀ * t) hζK
        exact h1.trans (by simp)
      · have h4 := hjm2 (θ (x₀ + b₀ * t))
        have h5 : |jm (θ (x₀ + b₀ * t))| ≤ max (-m) M :=
          abs_le.2 ⟨by linarith [le_max_left (-m) M, h4.1], h4.2.trans (le_max_right _ _)⟩
        exact h5.trans (by simp)
    · obtain ⟨ht1, ht2, ht3⟩ := ht
      have ht' := Ioo_subset_Icc_self ht1
      have h1 := hθt t (Ioo_subset_Ico_self ht1)
      obtain ⟨h2, h3⟩ := hline t ht'
      rw [h2] at h3
      have h4 := integrand_le (y₀ := y₀) hF hz₀m hb₀ h3 (hxm t ht') (v := deriv x t) hm (hJb t ht').1
      simp only [ζ, g, j] at *
      rw [hdζ t ht1 ht2, h1, ht3, hvd 0 t ht' ht2, hvd 2 t ht' ht2, h2]
      exact h4

end main

end HorizontalCurve

open HorizontalCurve in
/-- If an admitted curve lowers the energy of a line of a horizontal field, there is a family of plane maps that respects the
layer, starts at the identity, and moves a line to a curve of negative energy. -/
theorem exists_plane_family_horizontal {P : Plasma} {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    (hP : P.IsEquilibrium) (hF : P.IsHorizontal L₀ L₁ H) (hneg : ¬P.LineStable) :
    ∃ (q₀ y₀ : ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (J : ℝ → ℝ), q₀ ∈ Icc 0 H ∧ IsPlaneFamily false L₀ H Ψ J ∧
      planeEnergy P false L₀ H y₀ Ψ J q₀ < 0 := by
  obtain ⟨y₀, z₀, m, M, C, K, ζ₁, g₁, j₁, hm, hz₀, hζ1, hζ2, hζ3, hg1, hg2, hg3, hg4, hj1, hj2, hj3, hE1⟩ :=
    exists_line_data hP hF h₀ hH hneg
  have hG := continuous_integrand (y₀ := y₀) hP hF hH hm
  obtain ⟨q₀, d, r, C', ζ₂, g₂, hd, hq₀, hζ4, hζ5, hζ6, hg5, hg6, hr, hg7, hg8, hE2⟩ :=
    exists_graph hG (integrand_mono hm) h₀ hH hz₀ hζ1 hζ2 hζ3 hg1 hg2 hg3 hg4 hj1 hj3 hE1
  obtain ⟨r', ζ, g, J, hr', hζ, hζp, hζm, hg, hgp, hgr, hgi, hJ, hJp, hJm, hE⟩ :=
    exists_smooth_graph hG h₀ hd hr hq₀ hζ4 hζ5 hζ6 hg5 hg6 hg7 hg8 hj1 hj2 hj3 hE2
  obtain ⟨X, hX, hXg, hXp⟩ := exists_primitive h₀ hg hgp hgi
  obtain ⟨β, hβ, hβq, hβ0, hβ1, hβd⟩ := exists_fixed_tent (a := 0) (a' := d / 2) (b' := H - d / 2) (b := H) (q₀ := q₀)
    (by linarith) (by linarith) ⟨by linarith [hq₀.1], by linarith [hq₀.2]⟩
  have hq₀' : q₀ ∈ Icc 0 H := ⟨by linarith [hq₀.1], by linarith [hq₀.2]⟩
  refine ⟨q₀, y₀, planeMap q₀ β ζ X, J, hq₀', isPlaneFamily_planeMap h₀ le_rfl le_rfl hβ hβ0 hβ1 hβd hH hζ hζp hζm hX hXg
    hXp hr' hgr hJ hJp hm hJm, ?_⟩
  refine lt_of_eq_of_lt ?_ hE
  refine setIntegral_congr_fun measurableSet_Icc fun l _ => ?_
  have h1 := hζm l
  refine planeW_eq hF hq₀' ⟨by linarith [h1.1], by linarith [h1.2]⟩ (hJm l).1 (planeMap_one hβq l) ?_
  rw [fderiv_planeMap_snd hβ hζ hX hXg]
  simp [hβq]

end PlasmaEnergy
