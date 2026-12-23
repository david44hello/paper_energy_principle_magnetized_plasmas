-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.LemmaOne

public section

/-!
# The energy of plasma that is slightly compressed and bent at its own height is of second order
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

/-- A bound for the second Fréchet derivative bounds the quadratic remainder along a horizontal segment. -/
private theorem quadratic_remainder_le_of_second_fderiv_bound
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => g q.1 q.2) (Ioi 0 ×ˢ univ))
    {lo hi s x y M : ℝ} (hlo : 0 < lo)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (hM : ∀ t ∈ Icc lo hi,
      ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2)) (t, s)‖ ≤ M) :
    g y s ≤ g x s + deriv (fun V => g V s) x * (y - x) + M * (y - x) ^ 2 := by
  let F : ℝ × ℝ → ℝ := fun q => g q.1 q.2
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  let S : Set (ℝ × ℝ) := Icc (min x y) (max x y) ×ˢ Icc s s
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hF : ContDiffOn ℝ 2 F D := hg
  have hFd : ContDiffOn ℝ 1 (fderiv ℝ F) D :=
    hF.fderiv_of_isOpen hD (by norm_num)
  have hSD : S ⊆ D := by
    intro q hq
    refine ⟨lt_of_lt_of_le hlo ?_, mem_univ _⟩
    exact le_trans (le_min hx.1 hy.1) hq.1.1
  have hS : Convex ℝ S :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hxs : (x, s) ∈ S :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨le_rfl, le_rfl⟩⟩
  have hys : (y, s) ∈ S :=
    ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨le_rfl, le_rfl⟩⟩
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ F q := by
    intro q hq
    exact
      (hF.contDiffAt (hD.mem_nhds (hSD hq))).differentiableAt (by norm_num)
  have hdiff₂ : ∀ q ∈ S, DifferentiableAt ℝ (fderiv ℝ F) q := by
    intro q hq
    exact
      (hFd.contDiffAt (hD.mem_nhds (hSD hq))).differentiableAt (by norm_num)
  have hsecond : ∀ q ∈ S, ‖fderiv ℝ (fderiv ℝ F) q‖ ≤ M := by
    rintro ⟨t, u⟩ hq
    have hu : u = s := le_antisymm hq.2.2 hq.2.1
    subst u
    exact hM t
      ⟨(le_min hx.1 hy.1).trans hq.1.1,
        hq.1.2.trans (max_le hx.2 hy.2)⟩
  have hM0 : 0 ≤ M :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ F) (x, s))).trans (hM x hx)
  have hnorm (a b : ℝ) : ‖(a, s) - (b, s)‖ = |a - b| := by
    rw [Prod.norm_def]
    change max ‖a - b‖ ‖s - s‖ = |a - b|
    rw [sub_self, norm_zero, max_eq_left (norm_nonneg (a - b)), Real.norm_eq_abs]
  have hwidth : ∀ q ∈ S, ‖q - (x, s)‖ ≤ ‖(y, s) - (x, s)‖ := by
    rintro ⟨t, u⟩ hq
    have hu : u = s := le_antisymm hq.2.2 hq.2.1
    subst u
    have ht : t ∈ Icc (min x y) (max x y) := hq.1
    simp only [hnorm]
    rcases le_total x y with hxy | hyx
    · have ht' : t ∈ Icc x y := by
        simpa only [min_eq_left hxy, max_eq_right hxy] using ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht'.1),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith only [ht'.2]
    · have ht' : t ∈ Icc y x := by
        simpa only [min_eq_right hyx, max_eq_left hyx] using ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht'.2),
        abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith only [ht'.1]
  have hvar : ∀ q ∈ S,
      ‖fderiv ℝ F q - fderiv ℝ F (x, s)‖ ≤
        M * ‖(y, s) - (x, s)‖ := by
    intro q hq
    calc
      ‖fderiv ℝ F q - fderiv ℝ F (x, s)‖ ≤ M * ‖q - (x, s)‖ :=
        hS.norm_image_sub_le_of_norm_fderiv_le hdiff₂ hsecond hxs hq
      _ ≤ M * ‖(y, s) - (x, s)‖ :=
        mul_le_mul_of_nonneg_left (hwidth q hq) hM0
  have hrem :
      ‖F (y, s) - F (x, s) -
          fderiv ℝ F (x, s) ((y, s) - (x, s))‖ ≤
        (M * ‖(y, s) - (x, s)‖) * ‖(y, s) - (x, s)‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le' hdiff hvar hxs hys
  have hderiv :
      deriv (fun V => g V s) x = fderiv ℝ F (x, s) (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ => (t, s)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
    have hcomp :
        HasDerivAt (fun t : ℝ => g t s) (fderiv ℝ F (x, s) (1, 0)) x := by
      first
      | exact (hdiff (x, s) hxs).hasFDerivAt.comp_hasDerivAt x hline
      | simpa [F, Function.comp_def] using
          (((hdiff (x, s) hxs).hasFDerivAt.comp x hline.hasFDerivAt).hasDerivAt)
    exact hcomp.deriv
  have hvec :
      (y, s) - (x, s) = (y - x) • ((1, 0) : ℝ × ℝ) := by
    ext <;> simp
  have hlin :
      fderiv ℝ F (x, s) ((y, s) - (x, s)) =
        deriv (fun V => g V s) x * (y - x) := by
    rw [hvec]
    simp only [map_smul, ← hderiv, smul_eq_mul]
    ring
  simp only [hlin, hnorm y x] at hrem
  have hpoint :
      g y s - g x s - deriv (fun V => g V s) x * (y - x) ≤
        M * (y - x) ^ 2 := by
    calc
      g y s - g x s - deriv (fun V => g V s) x * (y - x) ≤
          |g y s - g x s - deriv (fun V => g V s) x * (y - x)| :=
        le_abs_self _
      _ ≤ (M * |y - x|) * |y - x| := by
        simpa only [F, Real.norm_eq_abs] using hrem
      _ = M * (y - x) ^ 2 := by
        rw [mul_assoc, ← pow_two, sq_abs]
  linarith only [hpoint]

/-- A function of two variables that is twice continuously differentiable for `V > 0` differs from its linear part in `V`
by at most a constant times the square of the change, uniformly on compact sets. -/
theorem exists_quadratic_bound {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => g q.1 q.2) (Ioi 0 ×ˢ univ))
    {r₁ r₂ s₁ s₂ : ℝ} (hr : 0 < r₁) : ∃ C ≥ 0, ∀ r ∈ Icc r₁ r₂, ∀ s ∈ Icc s₁ s₂, ∀ j ∈ Icc (1 / 2 : ℝ) (3 / 2),
      r * g (j / r) s ≤ r * g (1 / r) s + deriv (fun V => g V s) (1 / r) * (j - 1) + C * (j - 1) ^ 2 := by
  by_cases hrr : r₁ ≤ r₂
  · by_cases hss : s₁ ≤ s₂
    · have hr₂ : 0 < r₂ := lt_of_lt_of_le hr hrr
      let lo : ℝ := (1 / 2 : ℝ) / r₂
      let hi : ℝ := (3 / 2 : ℝ) / r₁
      have hlo : 0 < lo := div_pos (by norm_num) hr₂
      have hhi : 0 < hi := div_pos (by norm_num) hr
      have hlo_mul : lo * r₂ = (1 / 2 : ℝ) := by
        dsimp [lo]
        field_simp [ne_of_gt hr₂] <;> ring
      have hhi_mul : hi * r₁ = (3 / 2 : ℝ) := by
        dsimp [hi]
        field_simp [ne_of_gt hr] <;> ring
      have hvol : ∀ r ∈ Icc r₁ r₂, ∀ j ∈ Icc (1 / 2 : ℝ) (3 / 2),
          j / r ∈ Icc lo hi := by
        intro r hrange j hj
        have hrpos : 0 < r := lt_of_lt_of_le hr hrange.1
        constructor
        · apply (le_div_iff₀ hrpos).2
          have hmon :=
            mul_le_mul_of_nonneg_left hrange.2 (le_of_lt hlo)
          nlinarith only [hmon, hlo_mul, hj.1]
        · apply (div_le_iff₀ hrpos).2
          have hmon :=
            mul_le_mul_of_nonneg_left hrange.1 (le_of_lt hhi)
          nlinarith only [hmon, hhi_mul, hj.2]
      let F : ℝ × ℝ → ℝ := fun q => g q.1 q.2
      let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
      let T : Set (ℝ × ℝ) := Icc lo hi ×ˢ Icc s₁ s₂
      let H : ℝ × ℝ → ℝ := fun q =>
        ‖fderiv ℝ (fderiv ℝ F) q‖
      have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
      have hF : ContDiffOn ℝ 2 F D := hg
      have hFd : ContDiffOn ℝ 1 (fderiv ℝ F) D :=
        hF.fderiv_of_isOpen hD (by norm_num)
      have hT : IsCompact T := isCompact_Icc.prod isCompact_Icc
      have hTD : T ⊆ D := by
        intro q hq
        exact ⟨lt_of_lt_of_le hlo hq.1.1, mem_univ _⟩
      have hHderiv : ContinuousOn (fderiv ℝ (fderiv ℝ F)) D :=
        hFd.continuousOn_fderiv_of_isOpen hD (by norm_num)
      have hH : ContinuousOn H T := by
        change ContinuousOn (fun q => ‖fderiv ℝ (fderiv ℝ F) q‖) T
        exact ContinuousOn.norm
          (E := (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
          (hHderiv.mono hTD)
      have hTne : T.Nonempty := by
        refine ⟨(1 / r₁, s₁), ?_⟩
        exact ⟨hvol r₁ ⟨le_rfl, hrr⟩ 1 (by norm_num), ⟨le_rfl, hss⟩⟩
      obtain ⟨q, hq, hmax⟩ := hT.exists_isMaxOn hTne hH
      have hM0 : 0 ≤ H q := by
        change 0 ≤ ‖fderiv ℝ (fderiv ℝ F) q‖
        exact norm_nonneg (fderiv ℝ (fderiv ℝ F) q)
      refine ⟨H q / r₁, div_nonneg hM0 (le_of_lt hr), ?_⟩
      intro r hrange s hsrange j hj
      have hrpos : 0 < r := lt_of_lt_of_le hr hrange.1
      have hpoint :
          g (j / r) s ≤
            g (1 / r) s +
              deriv (fun V => g V s) (1 / r) * (j / r - 1 / r) +
              H q * (j / r - 1 / r) ^ 2 := by
        apply quadratic_remainder_le_of_second_fderiv_bound
          (g := g) hg (lo := lo) (hi := hi) (s := s)
          (x := 1 / r) (y := j / r) (M := H q) hlo
          (hvol r hrange 1 (by norm_num)) (hvol r hrange j hj)
        intro t ht
        change H (t, s) ≤ H q
        first
        | exact hmax ⟨ht, hsrange⟩
        | exact hmax (t, s) ⟨ht, hsrange⟩
      have hcoeff : H q / r ≤ H q / r₁ := by
        apply (div_le_div_iff₀ hrpos hr).2
        exact mul_le_mul_of_nonneg_left hrange.1 hM0
      calc
        r * g (j / r) s ≤
            r * (g (1 / r) s +
              deriv (fun V => g V s) (1 / r) * (j / r - 1 / r) +
              H q * (j / r - 1 / r) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoint (le_of_lt hrpos)
        _ = r * g (1 / r) s +
              deriv (fun V => g V s) (1 / r) * (j - 1) +
              (H q / r) * (j - 1) ^ 2 := by
          field_simp [ne_of_gt hrpos] <;> ring
        _ ≤ r * g (1 / r) s +
              deriv (fun V => g V s) (1 / r) * (j - 1) +
              (H q / r₁) * (j - 1) ^ 2 :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (j - 1))) _
    · refine ⟨0, le_rfl, ?_⟩
      intro r hrange s hsrange
      exact (hss (le_trans hsrange.1 hsrange.2)).elim
  · refine ⟨0, le_rfl, ?_⟩
    intro r hrange
    exact (hrr (le_trans hrange.1 hrange.2)).elim

/-- If a point stays at places with the same potential and the same total pressure, the function `w` is at most of
second order in the compression `j - 1` and in the relative bending `k` of the field. -/
theorem Plasma.IsEquilibrium.exists_outer_bound {P : Plasma} (hP : P.IsEquilibrium) {K : Set Space} (hK : IsCompact K)
    (hKD : K ⊆ P.region.carrier) : ∃ C ≥ 0, ∀ a ∈ K, ∀ x v : Space, ∀ j ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ k : ℝ,
      P.potential x = P.potential a → P.totalPressure x = P.totalPressure a →
      ‖v‖ ^ 2 = ‖P.field a‖ ^ 2 * (1 + k ^ 2) → P.w a x v j ≤ C * ((j - 1) ^ 2 + k ^ 2) := by
  classical
  by_cases hne : K.Nonempty
  · have hρ : ContinuousOn P.density K :=
      hP.smooth_density.continuousOn.mono hKD
    have hs : ContinuousOn P.entropy K :=
      hP.smooth_entropy.continuousOn.mono hKD
    have hB : ContinuousOn (fun a => ‖P.field a‖ ^ 2) K :=
      (hP.smooth_field.continuousOn.mono hKD).norm.pow 2
    obtain ⟨a₁, ha₁, hρmin⟩ := hK.exists_isMinOn hne hρ
    obtain ⟨a₂, ha₂, hρmax⟩ := hK.exists_isMaxOn hne hρ
    obtain ⟨a₃, ha₃, hsmin⟩ := hK.exists_isMinOn hne hs
    obtain ⟨a₄, ha₄, hsmax⟩ := hK.exists_isMaxOn hne hs
    obtain ⟨a₅, ha₅, hBmax⟩ := hK.exists_isMaxOn hne hB
    obtain ⟨C₁, hC₁, hquad⟩ :=
      exists_quadratic_bound
        (g := P.gas.energy)
        (r₁ := P.density a₁) (r₂ := P.density a₂)
        (s₁ := P.entropy a₃) (s₂ := P.entropy a₄)
        hP.gas_regular.contDiffOn
        (hP.density_pos a₁ (hKD ha₁))
    refine ⟨C₁ + ‖P.field a₅‖ ^ 2, add_nonneg hC₁ (sq_nonneg _), ?_⟩
    intro a ha x v j hj k hpotential htotal hv
    have hrmem : P.density a ∈ Icc (P.density a₁) (P.density a₂) := by
      constructor
      · first
        | exact hρmin ha
        | exact hρmin a ha
      · first
        | exact hρmax ha
        | exact hρmax a ha
    have hsmem : P.entropy a ∈ Icc (P.entropy a₃) (P.entropy a₄) := by
      constructor
      · first
        | exact hsmin ha
        | exact hsmin a ha
      · first
        | exact hsmax ha
        | exact hsmax a ha
    have hb : ‖P.field a‖ ^ 2 ≤ ‖P.field a₅‖ ^ 2 := by
      first
      | exact hBmax ha
      | exact hBmax a ha
    have hgas := hquad (P.density a) hrmem (P.entropy a) hsmem j hj
    have hstate := hP.state a (hKD ha)
    unfold Gas.pressure at hstate
    have hderiv :
        deriv (fun V => P.gas.energy V (P.entropy a)) (1 / P.density a) =
          -P.pressure a := by
      linarith only [hstate]
    rw [hderiv] at hgas
    have hrpos : 0 < P.density a := hP.density_pos a (hKD ha)
    have hjpos : 0 < j := by
      linarith [hj.1]
    have hdenpos : 0 < 2 * j := by
      positivity
    have hscale : 0 ≤ ‖P.field a₅‖ ^ 2 * (2 * j - 1) :=
      mul_nonneg (sq_nonneg _) (by linarith [hj.1])
    have hcoeff : ‖P.field a‖ ^ 2 / (2 * j) ≤ ‖P.field a₅‖ ^ 2 := by
      apply (div_le_iff₀ hdenpos).2
      nlinarith only [hb, hscale]
    have hfield_bound :=
      mul_le_mul_of_nonneg_right hcoeff
        (add_nonneg (sq_nonneg (j - 1)) (sq_nonneg k))
    have hw : P.w a x v j =
        P.density a *
            (P.gas.energy (j / P.density a) (P.entropy a) -
              P.gas.energy (1 / P.density a) (P.entropy a)) +
          P.pressure a * (j - 1) +
          (‖P.field a‖ ^ 2 / (2 * j)) * ((j - 1) ^ 2 + k ^ 2) := by
      unfold Plasma.w
      rw [hpotential, htotal, hv]
      unfold Plasma.totalPressure
      field_simp [ne_of_gt hjpos, ne_of_gt hrpos] <;> ring
    rw [hw]
    nlinarith only [hgas, hfield_bound, mul_nonneg hC₁ (sq_nonneg k)]
  · refine ⟨0, le_rfl, ?_⟩
    intro a ha
    exact (hne ⟨a, ha⟩).elim

end PlasmaEnergy
