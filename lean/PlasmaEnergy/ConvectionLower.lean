-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.TheoremThree
public import PlasmaEnergy.Example
public import PlasmaEnergy.UpperBound

public section

/-!
# Proposition 8: states of lower energy

The curve of the proof: the height is divided into twelve equal cells. The gas rises and then rests against the upper
plate, and the function `J` is constant in every cell. The integrand of the line energy is affine in every cell, so the
energy is a rational number at `B² = 141/40`. For weaker fields the energy change of the same map is smaller.
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

namespace ConvectionLower

/-! ## The curve and the function `J` -/

/-- The cube root of `J` on the twelve cells. -/
noncomputable def root : ℕ → ℝ
  | 0 => 21 / 20
  | 1 => 22 / 20
  | 2 => 23 / 20
  | 3 => 24 / 20
  | 4 => 26 / 20
  | 5 => 26 / 20
  | 6 => 26 / 20
  | 7 => 25 / 20
  | 8 => 24 / 20
  | 9 => 23 / 20
  | 10 => 21 / 20
  | _ => 18 / 20

/-- The increase of the height of the curve over each cell. -/
noncomputable def rise : ℕ → ℝ
  | 0 => 4 / 20
  | 1 => 4 / 20
  | 2 => 4 / 20
  | 3 => 4 / 20
  | 4 => 3 / 20
  | 5 => 1 / 20
  | _ => 0

/-- On cell `n` the height of the curve is `base n + rise n * u`, where `u` counts the cells. -/
noncomputable def base : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 4 / 20
  | 5 => 14 / 20
  | _ => 1

/-- The height of the curve as a function of `u = 12 z`. It is concave, so it is a minimum of affine functions. -/
noncomputable def lift (u : ℝ) : ℝ := min (min (4 * u) (4 + 3 * u)) (min (14 + u) 20) / 20

theorem lift_eq {n : ℕ} (hn : n < 12) {u : ℝ} (h0 : n ≤ u) (h1 : u ≤ n + 1) : lift u = base n + rise n * u := by
  unfold lift
  interval_cases n <;> simp only [base, rise] <;> norm_num at h0 h1 <;> simp only [min_def] <;> split_ifs <;> linarith

theorem lift_continuous : Continuous lift := by unfold lift; fun_prop

theorem lift_zero : lift 0 = 0 := by simp [lift]

theorem lift_twelve : lift 12 = 1 := by norm_num [lift]

theorem lift_mem {u : ℝ} (hu : 0 ≤ u) : 0 ≤ lift u ∧ lift u ≤ 1 := by
  unfold lift
  constructor
  · have : 0 ≤ min (min (4 * u) (4 + 3 * u)) (min (14 + u) 20) := by
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith
    linarith
  · have : min (min (4 * u) (4 + 3 * u)) (min (14 + u) 20) ≤ 20 := (min_le_right _ _).trans (min_le_right _ _)
    linarith

theorem root_mem (n : ℕ) : 18 / 20 ≤ root n ∧ root n ≤ 26 / 20 := by
  unfold root; split <;> norm_num

/-- A function that is smooth on each of the twelve cells is piecewise smooth. -/
theorem piecewiseSmooth_of_cells {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ} (hB : 0 < B) {f : ℝ → F}
    {g : ℕ → ℝ → F} (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (hf : ∀ n : ℕ, n < 12 → ∀ t, (n : ℝ) < 12 * (B * t) → 12 * (B * t) < n + 1 → f t = g n t) :
    PiecewiseSmooth (1 / B) f := by
  have hc : Continuous fun t : ℝ => 12 * (B * t) := by fun_prop
  have hm : ∀ {r t : ℝ}, r < t → 12 * (B * r) < 12 * (B * t) := fun h => by gcongr
  constructor
  · intro t ht
    have h0 : 0 ≤ 12 * (B * t) := by have := ht.1; positivity
    have h1 : 12 * (B * t) < 12 := by have := (lt_div_iff₀' hB).1 ht.2; linarith
    have h2 := Nat.floor_le h0
    have h3 := Nat.lt_floor_add_one (12 * (B * t))
    have hn : ⌊12 * (B * t)⌋₊ < 12 := (Nat.floor_lt h0).2 (by exact_mod_cast h1)
    refine ⟨g ⌊12 * (B * t)⌋₊, hg _, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually_lt_const h3)] with r hr hr'
    exact hf _ hn r (h2.trans_lt (hm hr)) hr'
  · intro t ht
    have h0 : 0 < 12 * (B * t) := by have := ht.1; positivity
    have h1 : 12 * (B * t) ≤ 12 := by have := (le_div_iff₀' hB).1 ht.2; linarith
    obtain ⟨n, hn⟩ : ∃ n, ⌈12 * (B * t)⌉₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 h0).ne'
    have h2 : 12 * (B * t) ≤ n + 1 := by have := Nat.le_ceil (12 * (B * t)); rw [hn] at this; exact_mod_cast this
    have h3 : (n : ℝ) < 12 * (B * t) := Nat.lt_ceil.1 (by omega)
    have hn' : n < 12 := by
      have : ⌈12 * (B * t)⌉₊ ≤ 12 := Nat.ceil_le.2 (by exact_mod_cast h1)
      omega
    refine ⟨g n, hg _, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually_const_lt h3)] with r hr hr'
    exact hf _ hn' r hr' ((hm hr).trans_le h2)

/-! ## The integral over a cell -/

theorem integral_cell {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B) (n : ℕ) {α β : ℝ}
    (hf : ∀ t, (n : ℝ) < 12 * (B * t) → 12 * (B * t) < n + 1 → f t = α + β * (B * t)) :
    IntervalIntegrable f volume (n / (12 * B)) ((n + 1 : ℕ) / (12 * B)) ∧
      ∫ t in (n / (12 * B))..((n + 1 : ℕ) / (12 * B)), f t = (α + β * ((2 * n + 1) / 24)) / (12 * B) := by
  have hB' : 0 < 12 * B := by positivity
  have hle : (n / (12 * B) : ℝ) ≤ (n + 1 : ℕ) / (12 * B) := by gcongr; simp
  have h : EqOn (fun t => α + β * (B * t)) f (uIoo (n / (12 * B)) ((n + 1 : ℕ) / (12 * B))) := by
    intro t ht
    rw [uIoo_of_le hle, mem_Ioo, div_lt_iff₀ hB', lt_div_iff₀ hB'] at ht
    push_cast at ht
    exact (hf t (by linarith) (by linarith)).symm
  have hc : Continuous fun t => α + β * (B * t) := by fun_prop
  refine ⟨(hc.intervalIntegrable _ _).congr_uIoo h, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo h, intervalIntegral.integral_add (by simp)
    ((by fun_prop : Continuous fun t => β * (B * t)).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  push_cast
  field_simp
  ring

/-! ## The energy of the curve -/

/-- The vertical unit vector. -/
noncomputable def up : Space := EuclideanSpace.single 2 1

theorem smul_up_two (r : ℝ) : (r • up) 2 = r := by simp [up]

theorem field_eq_smul (B : ℝ) : (!₂[0, 0, B] : Space) = B • up := by ext i; fin_cases i <;> simp [up]

theorem norm_smul_up (r : ℝ) : ‖r • up‖ ^ 2 = r ^ 2 := by simp [norm_smul, up]

variable {g : Gas} {s : Space → ℝ} {B L₀ L₁ : ℝ}

/-- The entropy fits the pressure `21 - 20 z` at the density `1`. -/
theorem exists_entropy (hg : g.IsIdeal (5 / 3)) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) :
    ∃ k : ℝ → ℝ, (∀ V > 0, ∀ r, g.energy V r = k r * V ^ (1 - 5 / 3 : ℝ) / (5 / 3 - 1)) ∧
      ∀ a : Space, 0 ≤ a 2 → a 2 ≤ 1 → k (s a) = 21 - 20 * a 2 := by
  obtain ⟨k, -, hk⟩ := hg
  refine ⟨k, hk, fun a h0 h1 => ?_⟩
  have h2 := hP.state a ⟨h0, h1⟩
  simp only [convectionLayer, div_one] at h2
  rw [h2, Gas.pressure_one (by norm_num) hk]

/-- The function `w` for a vertical curve with `J = K³`. -/
theorem w_eq {k : ℝ → ℝ} (hk : ∀ V > 0, ∀ r, g.energy V r = k r * V ^ (1 - 5 / 3 : ℝ) / (5 / 3 - 1)) {z Z S K : ℝ}
    (hs : k (s (z • up)) = 21 - 20 * z) (hK : 0 < K) :
    (convectionLayer g s B L₀ L₁).w (z • up) (Z • up) ((B * S) • up) (K ^ 3)
      = 3 / 2 * (21 - 20 * z) * ((K ^ 2)⁻¹ - 1) + 20 * (Z - z) + B ^ 2 / 2 * (S ^ 2 / K ^ 3 - 1)
        + (21 - 20 * Z + B ^ 2 / 2) * K ^ 3 - (21 - 20 * z + B ^ 2 / 2) := by
  have h1 : (K ^ 3) ^ (1 - 5 / 3 : ℝ) = (K ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast K 3, ← Real.rpow_mul hK.le, ← Real.rpow_natCast K 2, ← Real.rpow_neg hK.le]
    norm_num
  simp only [Plasma.w, Plasma.totalPressure, convectionLayer, div_one, one_mul, field_eq_smul, norm_smul_up,
    smul_up_two]
  rw [hk _ (by positivity), hk _ one_pos, h1, hs, Real.one_rpow]
  ring

/-- The constant term of the integrand on cell `n`. -/
noncomputable def coeff₀ (b : ℝ) (n : ℕ) : ℝ :=
  63 / 2 * ((root n ^ 2)⁻¹ - 1) + 20 * base n + b / 2 * ((12 * rise n) ^ 2 / root n ^ 3 - 1)
    + (21 - 20 * base n + b / 2) * root n ^ 3 - (21 + b / 2)

/-- The slope of the integrand on cell `n`. -/
noncomputable def coeff₁ (n : ℕ) : ℝ :=
  -30 * ((root n ^ 2)⁻¹ - 1) + 20 * (12 * rise n - 1) - 240 * rise n * root n ^ 3 + 20

/-- The energy of the curve is negative at `B² = 141/40`. -/
theorem sum_neg : ∑ n ∈ Finset.range 12, (coeff₀ (141 / 40) n + coeff₁ n * ((2 * n + 1) / 24)) < 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff₀, coeff₁, root, rise, base]
  norm_num

/-- The vertical line through the origin is a line of the field. -/
theorem isLine (g : Gas) (s : Space → ℝ) (L₀ L₁ : ℝ) (hB : 0 < B) :
    (convectionLayer g s B L₀ L₁).IsLine (fun t => (B * t) • up) (1 / B) where
  pos := by positivity
  mem := by
    intro t ht
    change 0 ≤ ((B * t) • up) 2 ∧ ((B * t) • up) 2 ≤ 1
    rw [smul_up_two]
    exact ⟨mul_nonneg hB.le ht.1, (le_div_iff₀' hB).1 ht.2⟩
  hasDerivWithinAt := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (B * t) • up) (B • up) t := by
      simpa using ((hasDerivAt_id t).const_mul B).smul_const up
    rw [← field_eq_smul] at h1
    exact h1.hasDerivWithinAt
  inner_notMem_held := by
    intro t ht h
    have h1 : ((B * t) • up) 2 = 0 ∨ ((B * t) • up) 2 = 1 := h
    rw [smul_up_two] at h1
    have h2 := mul_pos hB ht.1
    have h3 := (lt_div_iff₀' hB).1 ht.2
    rcases h1 with h1 | h1 <;> linarith
  ends := Or.inl ⟨Or.inl (by rw [smul_up_two]; simp), Or.inr (by rw [smul_up_two]; field_simp)⟩

/-- The curve and the function `J` of the proof are admitted. -/
theorem isCompetitor (g : Gas) (s : Space → ℝ) (L₀ L₁ : ℝ) (hB : 0 < B) :
    (convectionLayer g s B L₀ L₁).IsCompetitor (fun t => (B * t) • up) (1 / B) (fun t => lift (12 * (B * t)) • up)
      (fun t => root ⌊12 * (B * t)⌋₊ ^ 3) where
  deform := by
    have hT : B * (1 / B) = 1 := by field_simp
    refine ⟨fun r t => ((1 - r) * (B * t) + r * lift (12 * (B * t))) • up, ?_, ?_, ?_, ?_⟩
    · have := lift_continuous
      exact Continuous.continuousOn (by fun_prop)
    · intro r hr t ht
      change 0 ≤ (_ • up) 2 ∧ (_ • up) 2 ≤ 1
      rw [smul_up_two]
      have h1 : 0 ≤ B * t := mul_nonneg hB.le ht.1
      have h2 : B * t ≤ 1 := (le_div_iff₀' hB).1 ht.2
      obtain ⟨h3, h4⟩ := lift_mem (u := 12 * (B * t)) (by linarith)
      have h5 : 0 ≤ 1 - r := by linarith [hr.2]
      have h6 := hr.1
      constructor
      · positivity
      · nlinarith
    · intro t _
      simp
    · intro r _
      simp only [mul_zero, hT, lift_zero, lift_twelve, mul_one]
      simp
  smooth_curve := by
    refine piecewiseSmooth_of_cells hB (g := fun n t => (base n + rise n * (12 * (B * t))) • up) (fun n => by fun_prop) ?_
    intro n hn t h1 h2
    simp only [lift_eq hn h1.le h2.le]
  smooth_jacobian := by
    refine piecewiseSmooth_of_cells hB (g := fun n _ => root n ^ 3) (fun n => contDiff_const) ?_
    intro n hn t h1 h2
    have : ⌊12 * (B * t)⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h1.le)).2 ⟨h1.le, h2⟩
    simp only [this]
  bounds := by
    refine ⟨(18 / 20) ^ 3, by norm_num, (26 / 20) ^ 3, fun t _ => ?_⟩
    obtain ⟨h1, h2⟩ := root_mem ⌊12 * (B * t)⌋₊
    exact ⟨by gcongr, by gcongr⟩

/-- The integrand on cell `n`. -/
theorem w_cell {k : ℝ → ℝ} (hk : ∀ V > 0, ∀ r, g.energy V r = k r * V ^ (1 - 5 / 3 : ℝ) / (5 / 3 - 1))
    (hs : ∀ a : Space, 0 ≤ a 2 → a 2 ≤ 1 → k (s a) = 21 - 20 * a 2) {n : ℕ} (hn : n < 12) {t : ℝ}
    (h1 : (n : ℝ) < 12 * (B * t)) (h2 : 12 * (B * t) < n + 1) :
    (convectionLayer g s B L₀ L₁).w ((B * t) • up) (lift (12 * (B * t)) • up)
      (deriv (fun t => lift (12 * (B * t)) • up) t) (root ⌊12 * (B * t)⌋₊ ^ 3)
        = coeff₀ (B ^ 2) n + coeff₁ n * (B * t) := by
  have hc : Continuous fun t : ℝ => 12 * (B * t) := by fun_prop
  have h3 : HasDerivAt (fun t => (base n + rise n * (12 * (B * t))) • up) ((B * (12 * rise n)) • up) t := by
    refine ((((((hasDerivAt_id t).const_mul B).const_mul 12).const_mul (rise n)).const_add (base n)).smul_const
      up).congr_deriv ?_
    congr 1
    ring
  have h4 : (fun t => lift (12 * (B * t)) • up) =ᶠ[nhds t] fun t => (base n + rise n * (12 * (B * t))) • up := by
    filter_upwards [hc.continuousAt.eventually_const_lt h1, hc.continuousAt.eventually_lt_const h2] with r hr hr'
    rw [lift_eq hn hr.le hr'.le]
  have h5 : ⌊12 * (B * t)⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h1.le)).2 ⟨h1.le, h2⟩
  have h6 : 0 ≤ B * t := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h7 : B * t ≤ 1 := by have : (n : ℝ) + 1 ≤ 12 := by exact_mod_cast hn
                            linarith
  have h8 := hs ((B * t) • up) (by rwa [smul_up_two]) (by rwa [smul_up_two])
  rw [smul_up_two] at h8
  rw [h4.deriv_eq, h3.deriv, h5, lift_eq hn h1.le h2.le, w_eq hk h8 (by linarith [(root_mem n).1])]
  simp only [coeff₀, coeff₁]
  ring

/-- The energy of the curve. -/
theorem lineEnergy_eq {k : ℝ → ℝ} (hk : ∀ V > 0, ∀ r, g.energy V r = k r * V ^ (1 - 5 / 3 : ℝ) / (5 / 3 - 1))
    (hs : ∀ a : Space, 0 ≤ a 2 → a 2 ≤ 1 → k (s a) = 21 - 20 * a 2) (hB : 0 < B) :
    (convectionLayer g s B L₀ L₁).lineEnergy (fun t => (B * t) • up) (1 / B) (fun t => lift (12 * (B * t)) • up)
      (fun t => root ⌊12 * (B * t)⌋₊ ^ 3)
        = (∑ n ∈ Finset.range 12, (coeff₀ (B ^ 2) n + coeff₁ n * ((2 * n + 1) / 24))) / (12 * B) := by
  have h1 := fun (n : ℕ) (hn : n < 12) =>
    integral_cell hB n fun t h1 h2 => w_cell (L₀ := L₀) (L₁ := L₁) hk hs hn (t := t) h1 h2
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n : ℝ) / (12 * B)) (n := 12)
    fun n hn => (h1 n hn).1
  have h3 : ((12 : ℕ) : ℝ) / (12 * B) = 1 / B := by push_cast; field_simp
  simp only [h3, Nat.cast_zero, zero_div] at h2
  rw [Plasma.lineEnergy, ← h2, Finset.sum_div]
  exact Finset.sum_congr rfl fun n hn => (h1 n (Finset.mem_range.1 hn)).2

end ConvectionLower

open ConvectionLower

/-- At `B² = 141/40` the twelve-cell curve of the proof has negative energy. -/
theorem convectionLayer_not_lineStable {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ}
    (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB0 : 0 < B) (hB : B ^ 2 = 141 / 40) :
    ¬(convectionLayer g s B L₀ L₁).LineStable := by
  intro h
  obtain ⟨k, hk, hs⟩ := exists_entropy hg hP
  have h1 := h _ _ (isLine g s L₀ L₁ hB0) _ _ (isCompetitor g s L₀ L₁ hB0)
  rw [lineEnergy_eq hk hs hB0, hB] at h1
  exact h1.not_gt (div_neg_of_neg_of_pos sum_neg (by positivity))

namespace ConvectionLower

variable {L₀ L₁ : ℝ}

/-- The energy density depends on `B` only through the magnetic part. -/
theorem energyDensity_field (g : Gas) (s : Space → ℝ) (B B' L₀ L₁ : ℝ) (X : Space → Space) (a : Space) :
    (convectionLayer g s B' L₀ L₁).energyDensity X a = (convectionLayer g s B L₀ L₁).energyDensity X a
      + (B' ^ 2 - B ^ 2) / 2 * (‖fderiv ℝ X a up‖ ^ 2 / (fderiv ℝ X a).det) := by
  have h (b : ℝ) : ‖fderiv ℝ X a (b • up)‖ ^ 2 = b ^ 2 * ‖fderiv ℝ X a up‖ ^ 2 := by
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Plasma.energyDensity, convectionLayer, field_eq_smul, h]
  rw [mul_div_mul_comm, mul_div_mul_comm]
  ring

theorem continuousOn_magnetic {X : Space → Space} (hX : (layer L₀ L₁ 1 (plates 1)).IsPlasmaMap X) :
    ContinuousOn (fun a => ‖fderiv ℝ X a up‖ ^ 2 / (fderiv ℝ X a).det) (layer L₀ L₁ 1 (plates 1)).carrier :=
  ((hX.smooth.continuousOn_fderiv.clm_apply continuousOn_const).norm.pow 2).div hX.continuousOn_det
    fun a ha => (hX.det_pos a ha).ne'

/-- The magnetic energy of a uniform vertical field is the smallest one among all maps of the layer. -/
theorem integral_one_le_magnetic (h₀ : 0 < L₀) (h₁ : 0 < L₁) {X : Space → Space}
    (hX : (layer L₀ L₁ 1 (plates 1)).IsPlasmaMap X) :
    ∫ _ in (layer L₀ L₁ 1 (plates 1)).cell, (1 : ℝ)
      ≤ ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, ‖fderiv ℝ X a up‖ ^ 2 / (fderiv ℝ X a).det := by
  have hG : (layer L₀ L₁ 1 (plates 1)).IsRegular := layer_plates_isRegular h₀ h₁ one_pos
  set D := (layer L₀ L₁ 1 (plates 1)).carrier with hD
  let pr : Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hpr : ∀ a : Space, pr a = a 2 := fun a => rfl
  -- the vertical displacement is zero on both plates
  let f : Space → ℝ := fun a => pr (X a) - pr a
  have hf : ∀ a ∈ D, ContDiffAt ℝ 1 f a := fun a ha =>
    ((pr.contDiff.contDiffAt.comp a (hX.smooth.contDiffAt ha)).sub pr.contDiff.contDiffAt).of_le (by simp)
  have hf' : ∀ a ∈ D, fderiv ℝ f a up = fderiv ℝ X a up 2 - 1 := by
    intro a ha
    have h1 := (pr.hasFDerivAt.comp a (hX.smooth.differentiableAt ha).hasFDerivAt).sub pr.hasFDerivAt
    have h2 : HasFDerivAt f _ a := h1
    rw [h2.fderiv]
    simp [pr, up]
  have i0 : ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, fderiv ℝ f a up = 0 := by
    refine integral_partial_eq_zero h₀.le h₁.le zero_le_one 2 hf fun a _ h0 => ?_
    have hp : ∀ b ∈ plates 1, f b = 0 := fun b hb => by
      have : X b = b := hX.held b hb
      simp [f, this]
    rw [hp a (Or.inl h0), hp _ (Or.inr (by simp [h0]))]
  have cf : ContinuousOn (fun a => fderiv ℝ f a up) D := fun a ha =>
    (((hf a ha).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  -- the volume
  have i1 := integral_comp_mul_det hG hX (f := fun _ => (1 : ℝ)) fun _ _ _ _ => rfl
  simp only [one_mul] at i1
  have j0 := integrableOn_cell (held := plates 1) cf
  have j1 := integrableOn_cell (held := plates 1) hX.continuousOn_det
  have j2 := integrableOn_cell (held := plates 1) (continuousOn_magnetic hX)
  have j3 : IntegrableOn (fun _ : Space => (1 : ℝ)) (layer L₀ L₁ 1 (plates 1)).cell :=
    integrableOn_cell (held := plates 1) continuousOn_const
  have key : ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, (2 * fderiv ℝ f a up + 2 * 1 - (fderiv ℝ X a).det)
      ≤ ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, ‖fderiv ℝ X a up‖ ^ 2 / (fderiv ℝ X a).det := by
    refine setIntegral_mono_on (((j0.const_mul 2).add (j3.const_mul 2)).sub j1) j2 hG.measurableSet_cell
      fun a ha => ?_
    have haD := hG.cell_subset ha
    have hJ := hX.det_pos a haD
    have hv : (fderiv ℝ X a up 2) ^ 2 ≤ ‖fderiv ℝ X a up‖ ^ 2 := by
      rw [← sq_abs (fderiv ℝ X a up 2), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2
    rw [hf' a haD, le_div_iff₀ hJ]
    nlinarith [sq_nonneg (fderiv ℝ X a up 2 - (fderiv ℝ X a).det)]
  have total : ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, (2 * fderiv ℝ f a up + 2 * 1 - (fderiv ℝ X a).det)
      = ∫ _ in (layer L₀ L₁ 1 (plates 1)).cell, (1 : ℝ) := by
    have j4 : IntegrableOn (fun a => 2 * fderiv ℝ f a up + 2 * 1) (layer L₀ L₁ 1 (plates 1)).cell :=
      (j0.const_mul 2).add (j3.const_mul 2)
    rw [integral_sub j4 j1, integral_add (j0.const_mul 2) (j3.const_mul 2),
      integral_const_mul, integral_const_mul, i0, i1]
    ring
  rw [← total]
  exact key

end ConvectionLower

/-- For a map of the layer the energy change does not decrease when `B²` grows. -/
theorem convectionLayer_energy_mono {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B B' L₀ L₁ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium)
    (hP' : (convectionLayer g s B' L₀ L₁).IsEquilibrium) (hB : B ^ 2 ≤ B' ^ 2) {X : Space → Space}
    (hX : (layer L₀ L₁ 1 (plates 1)).IsPlasmaMap X) :
    (convectionLayer g s B L₀ L₁).energy X - (convectionLayer g s B L₀ L₁).energy id
      ≤ (convectionLayer g s B' L₀ L₁).energy X - (convectionLayer g s B' L₀ L₁).energy id := by
  have h : ∀ Y : Space → Space, (layer L₀ L₁ 1 (plates 1)).IsPlasmaMap Y →
      (convectionLayer g s B' L₀ L₁).energy Y = (convectionLayer g s B L₀ L₁).energy Y + (B' ^ 2 - B ^ 2) / 2
        * ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, ‖fderiv ℝ Y a up‖ ^ 2 / (fderiv ℝ Y a).det := by
    intro Y hY
    have i1 : IntegrableOn ((convectionLayer g s B L₀ L₁).energyDensity Y) (layer L₀ L₁ 1 (plates 1)).cell :=
      integrableOn_cell (held := plates 1) (hP.continuousOn_energyDensity hY)
    have i2 := integrableOn_cell (held := plates 1) (continuousOn_magnetic hY)
    rw [← integral_const_mul]
    exact (integral_congr_ae (ae_of_all _ fun a => energyDensity_field g s B B' L₀ L₁ Y a)).trans
      (integral_add i1 (i2.const_mul _))
  have h1 : ∫ a in (layer L₀ L₁ 1 (plates 1)).cell, ‖fderiv ℝ (id : Space → Space) a up‖ ^ 2
      / (fderiv ℝ (id : Space → Space) a).det = ∫ _ in (layer L₀ L₁ 1 (plates 1)).cell, (1 : ℝ) := by
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp [up, ContinuousLinearMap.det]
  rw [h X hX, h id (Region.isPlasmaMap_id _), h1]
  have h2 := mul_le_mul_of_nonneg_left (integral_one_le_magnetic h₀ h₁ hX) (by linarith : 0 ≤ (B' ^ 2 - B ^ 2) / 2)
  linarith

namespace ConvectionLower

variable {g : Gas} {s : Space → ℝ} {B L₀ L₁ : ℝ}

/-- The layer stays an equilibrium when the uniform field changes. -/
theorem isEquilibrium_of_field (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (B' : ℝ) :
    (convectionLayer g s B' L₀ L₁).IsEquilibrium where
  region_regular := hP.region_regular
  smooth_field := contDiff_const.smoothUpTo _
  smooth_pressure := hP.smooth_pressure
  smooth_density := hP.smooth_density
  smooth_entropy := hP.smooth_entropy
  smooth_potential := hP.smooth_potential
  periodic := fun a ha p hp => ⟨rfl, (hP.periodic a ha p hp).2⟩
  density_pos := hP.density_pos
  divergence_free := by
    intro a _
    simp [convectionLayer]
  force_balance := by
    intro a ha
    have h1 := hP.force_balance a ha
    have h2 : (convectionLayer g s B' L₀ L₁).totalPressure = fun a => (convectionLayer g s B L₀ L₁).totalPressure a
        + (‖(!₂[0, 0, B'] : Space)‖ ^ 2 / 2 - ‖(!₂[0, 0, B] : Space)‖ ^ 2 / 2) := by
      funext a; simp only [Plasma.totalPressure, convectionLayer]; ring
    rw [h2]
    simp only [gradient, fderiv_add_const]
    simp only [gradient] at h1
    simpa [convectionLayer] using h1
  tangent := by
    intro a ha
    have h1 := frontier_layer (L₀ := L₀) (L₁ := L₁) (held := plates 1) one_pos
    exact absurd (h1 ▸ ha.1 : a ∈ plates 1) ha.2
  gas_regular := hP.gas_regular
  pressure_pos := hP.pressure_pos
  state := hP.state

/-- The field of the layer is vertical. -/
theorem isVertical (g : Gas) (s : Space → ℝ) (L₀ L₁ : ℝ) (hB : 0 < B) :
    (convectionLayer g s B L₀ L₁).IsVertical L₀ L₁ 1 where
  region_eq := rfl
  field_eq := fun a _ => ⟨by simp [convectionLayer], by simp [convectionLayer], by simpa [convectionLayer] using hB⟩
  totalPressure := fun a _ b _ h => by simp only [Plasma.totalPressure, convectionLayer, h]
  density := fun _ _ _ _ _ => rfl
  potential := fun a _ b _ h => by simp only [convectionLayer, h]

end ConvectionLower

/-- **Proposition 8**, lower states. If `B² ≤ 141/40`, the layer in equilibrium with an ideal gas, `γ = 5/3`, has admissible
states whose energy is lower than that of the equilibrium, for all horizontal periods. The entropy `s` is any function for
which the layer is an equilibrium. Here `141/40` is `3/2` times the value `47/20` of the first part. -/
theorem convectionLayer_exists_lower {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB : B ^ 2 ≤ 141 / 40) :
    ∃ X, (convectionLayer g s B L₀ L₁).region.IsAdmissible X ∧
      (convectionLayer g s B L₀ L₁).energy X < (convectionLayer g s B L₀ L₁).energy id := by
  have hb : 0 < √(141 / 40 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hb2 : √(141 / 40 : ℝ) ^ 2 = 141 / 40 := Real.sq_sqrt (by norm_num)
  have hP' := isEquilibrium_of_field hP √(141 / 40)
  obtain ⟨Y, hY, hlow, -⟩ := (straight_field_criterion h₀ h₁ one_pos hP' (Or.inl (isVertical g s L₀ L₁ hb))).2
    (convectionLayer_not_lineStable hg hP' hb hb2) 1 one_pos
  have hm := hY.isPlasmaMap 1 (by simp)
  refine ⟨Y 1, ⟨hm, Y, hY, fun _ _ => rfl⟩, ?_⟩
  have h1 := convectionLayer_energy_mono hg h₀ h₁ hP hP' (by rw [hb2]; exact hB) hm
  linarith

end PlasmaEnergy
