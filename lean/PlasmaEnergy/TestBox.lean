-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.CurlInequality
public import PlasmaEnergy.FrozenPotential

public section

/-!
# Proposition 18: the line test is not necessary

The box `0 ≤ x ≤ 2π`, `-π ≤ y ≤ π`, `0 ≤ z ≤ π` with the force-free field `B₀ = (√2 ψ, ∂ψ/∂z, -∂ψ/∂y)`,
`ψ = cos (√2 (z - π/2)) + ½ cos y sin z`, in a gas of uniform pressure without gravity. The walls `z = 0` and `z = π` are free,
the other four walls hold the ends of the lines.
-/

open scoped ContDiff Gradient Topology
open MeasureTheory Set

namespace PlasmaEnergy

namespace TestBox

/-- The phase `√2 (z - π/2)`. -/
@[expose] noncomputable def phase (a : Space) : ℝ := √2 * (a 2 - Real.pi / 2)

theorem hasFDerivAt_apply (i : Fin 3) (a : Space) :
    HasFDerivAt (fun x : Space => x i) (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ) a :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt

theorem hasFDerivAt_phase (a : Space) :
    HasFDerivAt phase (√2 • (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ)) a :=
  ((hasFDerivAt_apply 2 a).sub_const (Real.pi / 2)).const_mul √2

theorem testPsi_eq (a : Space) : testPsi a = Real.cos (phase a) + 1 / 2 * (Real.cos (a 1) * Real.sin (a 2)) := by
  rw [testPsi, phase]; ring

theorem fderiv_testPsi (a v : Space) : fderiv ℝ testPsi a v
    = -(√2 * Real.sin (phase a) * v 2) + 1 / 2 * (Real.cos (a 1) * Real.cos (a 2) * v 2
      - Real.sin (a 1) * Real.sin (a 2) * v 1) := by
  have h := ((hasFDerivAt_phase a).cos).add
    (((hasFDerivAt_apply 1 a).cos.mul (hasFDerivAt_apply 2 a).sin).const_mul (1 / 2))
  have h1 : testPsi = (fun x => Real.cos (phase x))
      + fun x : Space => 1 / 2 * (Real.cos (x 1) * Real.sin (x 2)) := funext testPsi_eq
  rw [h1]
  refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp
  ring

end TestBox

open TestBox in
/-- The field in coordinates. -/
theorem testField_eq (a : Space) : testField a = !₂[√2 * testPsi a,
    -(√2 * Real.sin (√2 * (a 2 - Real.pi / 2))) + 1 / 2 * Real.cos (a 1) * Real.cos (a 2),
    1 / 2 * Real.sin (a 1) * Real.sin (a 2)] := by
  rw [testField, fderiv_testPsi, fderiv_testPsi]
  ext i
  fin_cases i <;> simp [phase] <;> ring

namespace TestBox

theorem contDiff_testPsi : ContDiff ℝ ∞ testPsi := by
  unfold testPsi; fun_prop

theorem testField_zero (a : Space) :
    testField a 0 = √2 * Real.cos (phase a) + √2 / 2 * (Real.cos (a 1) * Real.sin (a 2)) := by
  rw [testField_eq]; simp [testPsi_eq]; ring

theorem testField_one (a : Space) :
    testField a 1 = -(√2 * Real.sin (phase a)) + 1 / 2 * (Real.cos (a 1) * Real.cos (a 2)) := by
  rw [testField_eq]; simp [phase]; ring

theorem testField_two (a : Space) : testField a 2 = 1 / 2 * (Real.sin (a 1) * Real.sin (a 2)) := by
  rw [testField_eq]; simp; ring

theorem contDiff_testField : ContDiff ℝ ∞ testField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, testField_zero, phase]; fun_prop
  · simp only [Fin.mk_one, testField_one, phase]; fun_prop
  · simp only [Fin.reduceFinMk, testField_two]; fun_prop

theorem fderiv_apply_apply {F : Space → Space} {a : Space} (hF : DifferentiableAt ℝ F a) (v : Space) (i : Fin 3) :
    fderiv ℝ F a v i = fderiv ℝ (fun x => F x i) a v := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp a hF.hasFDerivAt
  have h1 : fderiv ℝ (fun x => F x i) a = _ := h.fderiv
  rw [h1]; rfl

theorem differentiableAt_testField (a : Space) : DifferentiableAt ℝ testField a :=
  contDiff_testField.differentiable (by simp) a

theorem fderiv_testField_zero (a v : Space) : fderiv ℝ testField a v 0
    = √2 * (-(√2 * Real.sin (phase a) * v 2) + 1 / 2 * (Real.cos (a 1) * Real.cos (a 2) * v 2
      - Real.sin (a 1) * Real.sin (a 2) * v 1)) := by
  rw [fderiv_apply_apply (differentiableAt_testField a)]
  have h1 : (fun x => testField x 0) = fun x => √2 * testPsi x := funext fun x => by simp [testField]
  rw [h1, fderiv_const_mul (contDiff_testPsi.differentiable (by simp) a)]
  simp only [smul_apply, smul_eq_mul, fderiv_testPsi]

theorem fderiv_testField_one (a v : Space) : fderiv ℝ testField a v 1
    = -(2 * Real.cos (phase a) * v 2) - 1 / 2 * (Real.sin (a 1) * Real.cos (a 2) * v 1
      + Real.cos (a 1) * Real.sin (a 2) * v 2) := by
  rw [fderiv_apply_apply (differentiableAt_testField a)]
  have h := (((hasFDerivAt_phase a).sin).const_mul √2).neg.add
    (((hasFDerivAt_apply 1 a).cos.mul (hasFDerivAt_apply 2 a).cos).const_mul (1 / 2))
  have h1 : (fun x => testField x 1) = (-fun x => √2 * Real.sin (phase x))
      + fun x : Space => 1 / 2 * (Real.cos (x 1) * Real.cos (x 2)) := funext testField_one
  rw [h1]
  refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp
  linear_combination (-(Real.cos (phase a) * v 2)) * Real.mul_self_sqrt (zero_le_two (α := ℝ))

theorem fderiv_testField_two (a v : Space) : fderiv ℝ testField a v 2
    = 1 / 2 * (Real.cos (a 1) * Real.sin (a 2) * v 1 + Real.sin (a 1) * Real.cos (a 2) * v 2) := by
  rw [fderiv_apply_apply (differentiableAt_testField a)]
  have h := (((hasFDerivAt_apply 1 a).sin.mul (hasFDerivAt_apply 2 a).sin).const_mul (1 / 2))
  have h1 : (fun x => testField x 2) = fun x : Space => 1 / 2 * (Real.sin (x 1) * Real.sin (x 2)) :=
    funext testField_two
  rw [h1]
  refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp
  ring

theorem testField_ne_zero (a : Space) : testField a ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Space => x 0) h
  have h1 := congrArg (fun x : Space => x 1) h
  simp only [testField_zero, testField_one, PiLp.zero_apply] at h0 h1
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hp := Real.sin_sq_add_cos_sq (phase a)
  have hz := Real.sin_sq_add_cos_sq (a 2)
  have hy := Real.sin_sq_add_cos_sq (a 1)
  have e0 : 2 * Real.cos (phase a) ^ 2 = 1 / 2 * (Real.cos (a 1) ^ 2 * Real.sin (a 2) ^ 2) := by
    have : √2 * Real.cos (phase a) = -(√2 / 2 * (Real.cos (a 1) * Real.sin (a 2))) := by linarith
    have h3 := congrArg (fun x => x ^ 2) this
    simp only [mul_pow, neg_sq, div_pow, h2] at h3
    linarith
  have e1 : 2 * Real.sin (phase a) ^ 2 = 1 / 4 * (Real.cos (a 1) ^ 2 * Real.cos (a 2) ^ 2) := by
    have : √2 * Real.sin (phase a) = 1 / 2 * (Real.cos (a 1) * Real.cos (a 2)) := by linarith
    have h3 := congrArg (fun x => x ^ 2) this
    simp only [mul_pow, h2] at h3
    linarith
  have hC : Real.cos (a 1) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  nlinarith [sq_nonneg (Real.cos (a 1)), sq_nonneg (Real.cos (a 2)), sq_nonneg (Real.sin (a 2)),
    mul_nonneg (sq_nonneg (Real.cos (a 1))) (sq_nonneg (Real.cos (a 2))),
    mul_nonneg (sq_nonneg (Real.cos (a 1))) (sq_nonneg (Real.sin (a 2)))]

end TestBox

open TestBox in
/-- **Proposition 18**, the field: it is force-free, `∇ × B₀ = √2 B₀`, and vanishes nowhere. -/
theorem curl_testField (a : Space) : curl testField a = √2 • testField a ∧ testField a ≠ 0 := by
  refine ⟨?_, testField_ne_zero a⟩
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  ext i
  fin_cases i
  · simp [curl, fderiv_testField_two, fderiv_testField_one, testField_zero]
    linear_combination (-(Real.cos (phase a)) - 1 / 2 * (Real.cos (a 1) * Real.sin (a 2))) * h2
  · simp [curl, fderiv_testField_zero, fderiv_testField_two, testField_one]
  · simp [curl, fderiv_testField_zero, fderiv_testField_one, testField_two]

/-- The field is tangent to the walls `z = 0` and `z = π`. -/
theorem testField_tangent {a : Space} (ha : a 2 = 0 ∨ a 2 = Real.pi) : testField a 2 = 0 := by
  rw [TestBox.testField_two]
  rcases ha with h | h <;> simp [h]

namespace TestBox

theorem trace_fderiv_testField (a : Space) : LinearMap.trace ℝ Space (fderiv ℝ testField a) = 0 := by
  rw [FieldFlow.trace_eq, Fin.sum_univ_three]
  simp [fderiv_testField_zero, fderiv_testField_one, fderiv_testField_two]

/-- A field that is parallel to its curl exerts no force. -/
theorem gradient_sq_of_curl {F : Space → Space} {a : Space} (hF : DifferentiableAt ℝ F a) {κ : ℝ}
    (h : curl F a = κ • F a) (p : ℝ) : ∇ (fun x => p + ‖F x‖ ^ 2 / 2) a = fderiv ℝ F a (F a) := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : HasFDerivAt (fun x => p + ‖F x‖ ^ 2 / 2) _ a := ((hF.hasFDerivAt.norm_sq).mul_const (2⁻¹)).const_add p
  have h2 : inner ℝ (∇ (fun x => p + ‖F x‖ ^ 2 / 2) a) v = fderiv ℝ (fun x => p + ‖F x‖ ^ 2 / 2) a v := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h3 := inner_curl_cross F a (F a) v
  have h4 : inner ℝ (F a) (cross (F a) v) = 0 := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [h, real_inner_smul_left, h4, mul_zero] at h3
  rw [h2, h1.fderiv]
  simp [real_inner_comm] at h3 ⊢
  linarith

end TestBox

namespace TestBox

/-- The lower ends of the three sides of the box. -/
@[expose] noncomputable def lo : Fin 3 → ℝ := ![0, -Real.pi, 0]

/-- The upper ends of the three sides of the box. -/
@[expose] noncomputable def hi : Fin 3 → ℝ := ![2 * Real.pi, Real.pi, Real.pi]

theorem lo_lt_hi (k : Fin 3) : lo k < hi k := by
  have := Real.pi_pos
  fin_cases k <;> simp [lo, hi] <;> linarith

theorem mem_boxSet {a : Space} : a ∈ boxSet ↔ ∀ k, lo k ≤ a k ∧ a k ≤ hi k := by
  simp [boxSet, lo, hi, Fin.forall_fin_succ]

/-- The open box. -/
@[expose] def openBox : Set Space := {a | ∀ k, lo k < a k ∧ a k < hi k}

theorem openBox_subset : openBox ⊆ boxSet := fun _ ha => mem_boxSet.2 fun k => ⟨(ha k).1.le, (ha k).2.le⟩

theorem isOpen_openBox : IsOpen openBox := by
  simp only [openBox, ofPred_forall]
  refine isOpen_iInter_of_finite fun k => ?_
  have h1 : IsOpen {a : Space | lo k < a k} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {a : Space | a k < hi k} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem isCompact_boxSet : IsCompact boxSet := by
  have h : boxSet = WithLp.toLp 2 '' Icc lo hi := by
    ext a
    rw [mem_boxSet]
    constructor
    · exact fun h => ⟨WithLp.ofLp a, ⟨fun k => (h k).1, fun k => (h k).2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ k
      exact ⟨hx.1 k, hx.2 k⟩
  rw [h]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem convex_boxSet : Convex ℝ boxSet := by
  have h : boxSet = ⋂ k : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ) ⁻¹' Icc (lo k) (hi k) := by
    ext a
    rw [mem_boxSet]
    simp
  rw [h]
  exact convex_iInter fun k =>
    (convex_Icc _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ).toLinearMap

theorem apply_isOpenMap (k : Fin 3) : IsOpenMap fun a : Space => a k := by
  have h : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ) := fun t =>
    ⟨EuclideanSpace.single k t, by simp⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ).isOpenMap h

theorem interior_boxSet : interior boxSet = openBox := by
  refine subset_antisymm (fun a ha k => ?_) (interior_maximal openBox_subset isOpen_openBox)
  have h1 : (fun a : Space => a k) '' interior boxSet ⊆ Icc (lo k) (hi k) := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_boxSet.1 (interior_subset hb) k
  have h2 := interior_maximal h1 (apply_isOpenMap k _ isOpen_interior) ⟨a, ha, rfl⟩
  rwa [interior_Icc] at h2

theorem mem_frontier_boxSet {a : Space} : a ∈ frontier boxSet ↔ a ∈ boxSet ∧ ∃ k, a k = lo k ∨ a k = hi k := by
  rw [frontier, isCompact_boxSet.isClosed.closure_eq, interior_boxSet, mem_sdiff]
  refine and_congr_right fun ha => ?_
  rw [mem_boxSet] at ha
  constructor
  · intro h
    by_contra! h1
    exact h fun k => ⟨lt_of_le_of_ne (ha k).1 (h1 k).1.symm, lt_of_le_of_ne (ha k).2 (h1 k).2⟩
  · rintro ⟨k, hk⟩ h
    rcases hk with hk | hk
    · exact (h k).1.ne' hk
    · exact (h k).2.ne hk

theorem openBox_nonempty : openBox.Nonempty :=
  ⟨WithLp.toLp 2 fun k => (lo k + hi k) / 2, fun k => by
    have := lo_lt_hi k
    constructor <;> simp only <;> linarith⟩

theorem mem_held {a : Space} : a ∈ testBox.held ↔
    a ∈ boxSet ∧ ((a 0 = lo 0 ∨ a 0 = hi 0) ∨ a 1 = lo 1 ∨ a 1 = hi 1) := by
  have h : a ∈ testBox.held ↔ a ∈ boxSet ∧ (a 0 = 0 ∨ a 0 = 2 * Real.pi ∨ a 1 = -Real.pi ∨ a 1 = Real.pi) := Iff.rfl
  rw [h, or_assoc]
  rfl

/-- A point of the wall that is not held lies on the lower or upper wall, inside of the four sides. -/
theorem mem_free {a : Space} (ha : a ∈ boxSet) (hh : a ∉ testBox.held) :
    (lo 0 < a 0 ∧ a 0 < hi 0) ∧ lo 1 < a 1 ∧ a 1 < hi 1 := by
  rw [mem_held] at hh
  have h := mem_boxSet.1 ha
  have h1 : ¬((a 0 = lo 0 ∨ a 0 = hi 0) ∨ a 1 = lo 1 ∨ a 1 = hi 1) := fun h' => hh ⟨ha, h'⟩
  push Not at h1
  exact ⟨⟨lt_of_le_of_ne (h 0).1 h1.1.1.symm, lt_of_le_of_ne (h 0).2 h1.1.2⟩,
    lt_of_le_of_ne (h 1).1 h1.2.1.symm, lt_of_le_of_ne (h 1).2 h1.2.2⟩

theorem height_of_frontier {a : Space} (ha : a ∈ frontier boxSet) (hh : a ∉ testBox.held) :
    a 2 = 0 ∨ a 2 = Real.pi := by
  obtain ⟨h1, k, hk⟩ := mem_frontier_boxSet.1 ha
  have h2 := mem_free h1 hh
  fin_cases k
  · rcases hk with hk | hk
    · exact absurd hk h2.1.1.ne'
    · exact absurd hk h2.1.2.ne
  · rcases hk with hk | hk
    · exact absurd hk h2.2.1.ne'
    · exact absurd hk h2.2.2.ne
  · simpa [lo, hi] using hk

theorem testBox_isRegular : testBox.IsRegular where
  isClosed := isCompact_boxSet.isClosed
  closure_interior := by
    change closure (interior boxSet) = boxSet
    rw [convex_boxSet.closure_interior_eq_closure_of_nonempty_interior
        (by rw [interior_boxSet]; exact openBox_nonempty),
      isCompact_boxSet.isClosed.closure_eq]
  volume_frontier := convex_boxSet.addHaar_frontier _
  add_mem := by
    intro a ha p hp
    rw [show p = 0 from hp, add_zero]; exact ha
  countable_periods := by
    change ((⊥ : AddSubgroup Space) : Set Space).Countable
    simp
  measurableSet_cell := isCompact_boxSet.isClosed.measurableSet
  cell_subset := subset_rfl
  existsUnique_cell := by
    intro a ha
    exact ⟨0, ⟨zero_mem _, by rw [add_zero]; exact ha⟩, fun p hp => hp.1⟩
  isClosed_held := by
    have h : ∀ (k : Fin 3) (r : ℝ), IsClosed {a : Space | a k = r} := fun k r =>
      isClosed_eq (by fun_prop) continuous_const
    exact isCompact_boxSet.isClosed.inter ((h 0 _).union ((h 0 _).union ((h 1 _).union (h 1 _))))
  held_subset := by
    intro a ha
    rw [mem_held] at ha
    refine mem_frontier_boxSet.2 ⟨ha.1, ?_⟩
    rcases ha.2 with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  held_add_mem := by
    intro a ha p hp
    rw [show p = 0 from hp, add_zero]; exact ha

end TestBox

namespace TestBox

/-- The line through a point of a free wall stays on this wall for a short time. -/
theorem exists_line_through {a : Space} (ha : a ∈ frontier boxSet \ testBox.held) :
    ∃ ε > 0, ∃ c : ℝ → Space, c 0 = a ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt c (testField (c t)) t ∧ c t ∈ boxSet := by
  have haD := (mem_frontier_boxSet.1 ha.1).1
  have h2 := height_of_frontier ha.1 ha.2
  have h3 := mem_free haD ha.2
  let W : Space → Space := fun p => !₂[testField p 0, testField p 1, 0]
  have hW : ContDiff ℝ 1 W := by
    have h4 := contDiff_euclidean.1 (contDiff_testField.of_le (m := 1) (by simp))
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact h4 0
    · exact h4 1
    · exact contDiff_const
  obtain ⟨c, hc0, ε, hε, hc⟩ :=
    (hW.contDiffAt (x := a)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hc
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hz : ∀ t ∈ Ioo (-ε) ε, c t 2 = a 2 := by
    have hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => c s 2) 0 t := fun t ht =>
      (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hc t ht)
    intro t ht
    have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ε) ε).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv) ht h0
    rwa [hc0] at h5
  have hO : IsOpen {p : Space | (lo 0 < p 0 ∧ p 0 < hi 0) ∧ lo 1 < p 1 ∧ p 1 < hi 1} := by
    have h5 : ∀ k, IsOpen {p : Space | lo k < p k} := fun k => isOpen_lt continuous_const (by fun_prop)
    have h6 : ∀ k, IsOpen {p : Space | p k < hi k} := fun k => isOpen_lt (by fun_prop) continuous_const
    exact ((h5 0).inter (h6 0)).inter ((h5 1).inter (h6 1))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ {p : Space | (lo 0 < p 0 ∧ p 0 < hi 0) ∧ lo 1 < p 1 ∧ p 1 < hi 1} :=
    (hc 0 h0).continuousAt.eventually_mem (hO.mem_nhds (by rw [hc0]; exact h3))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε δ, lt_min hε hδ, c, hc0, fun t ht => ?_⟩
  have ht1 : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  have ht2 : dist t 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  have h7 := hball ht2
  have h8 := hz t ht1
  constructor
  · have h9 : W (c t) = testField (c t) := by
      have h10 := testField_tangent (a := c t) (by rw [h8]; exact h2)
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact h10.symm
    rw [← h9]
    exact hc t ht1
  · refine mem_boxSet.2 fun k => ?_
    fin_cases k
    · exact ⟨h7.1.1.le, h7.1.2.le⟩
    · exact ⟨h7.2.1.le, h7.2.2.le⟩
    · have h11 := mem_boxSet.1 haD 2
      simp only [Fin.reduceFinMk, h8]
      exact h11

end TestBox

open TestBox in
/-- For every regular gas, every density `ρ₀ > 0` and every entropy there is a plasma in equilibrium with this field in the
box, with uniform pressure and without gravity. -/
theorem exists_isTestBox {g : Gas} (hg : g.IsRegular) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (s₀ : ℝ) :
    ∃ P : Plasma, P.gas = g ∧ P.IsEquilibrium ∧ P.IsTestBox ∧ (∀ a, P.density a = ρ₀) ∧ ∀ a, P.entropy a = s₀ := by
  let P : Plasma :=
    { region := testBox
      gas := g
      field := testField
      pressure := fun _ => g.pressure (1 / ρ₀) s₀
      density := fun _ => ρ₀
      entropy := fun _ => s₀
      potential := fun _ => 0 }
  refine ⟨P, rfl, ⟨⟨testBox_isRegular, contDiff_testField.smoothUpTo _, contDiff_const.smoothUpTo _,
    contDiff_const.smoothUpTo _, contDiff_const.smoothUpTo _, contDiff_const.smoothUpTo _, ?_, fun _ _ => hρ,
    fun a _ => trace_fderiv_testField a, ?_, fun a ha => exists_line_through ha⟩, hg,
    fun _ _ => hg.pressure_pos _ (one_div_pos.2 hρ) _, fun _ _ => rfl⟩,
    ⟨rfl, fun _ _ => rfl, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩, fun _ => rfl, fun _ => rfl⟩
  · intro a _ p hp
    rw [show p = 0 from hp, add_zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro a _
    have h := gradient_sq_of_curl (differentiableAt_testField a) (curl_testField a).1 (g.pressure (1 / ρ₀) s₀)
    change ∇ (fun x => g.pressure (1 / ρ₀) s₀ + ‖testField x‖ ^ 2 / 2) a - fderiv ℝ testField a (testField a)
      + ρ₀ • ∇ (fun _ : Space => (0 : ℝ)) a = 0
    rw [h, gradient_fun_const, smul_zero, add_zero, sub_self]

namespace TestBox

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

theorem norm_sq_vec (r s t : ℝ) : ‖(!₂[r, s, t] : Space)‖ ^ 2 = r ^ 2 + s ^ 2 + t ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The strength of the field in the middle plane. -/
theorem norm_sq_testField_mid (r s : ℝ) : ‖testField !₂[r, s, Real.pi / 2]‖ ^ 2
    = 9 / 4 + 2 * Real.cos s + 1 / 4 * Real.cos s ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 := Real.sin_sq_add_cos_sq s
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, testField_zero, testField_one, testField_two, phase]
  simp
  linear_combination (1 + Real.cos s / 2) ^ 2 * h2 + 1 / 4 * h3

/-- The speed along the line in the middle of the box. -/
@[expose] noncomputable def speed : ℝ := √2 * (3 / 2)

theorem speed_pos : 0 < speed := by unfold speed; positivity

theorem speed_sq : speed ^ 2 = 9 / 2 := by
  rw [speed, mul_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- The family of curves from the line `r = 0` to the competitor `r = 1`. -/
@[expose] noncomputable def bend (r t : ℝ) : Space :=
  !₂[speed * t, r * (1 / 2 * Real.sin (speed * t / 2)), Real.pi / 2]

theorem testField_bend_zero (t : ℝ) : testField (bend 0 t) = !₂[speed, 0, 0] := by
  ext i
  fin_cases i
  · simp [testField_zero, bend, phase, speed]; ring
  · simp [testField_one, bend, phase]
  · simp [testField_two, bend]

theorem hasDerivAt_bend (r t : ℝ) :
    HasDerivAt (bend r) !₂[speed, r * (1 / 2 * (Real.cos (speed * t / 2) * (speed / 2))), 0] t := by
  have h1 : HasDerivAt (fun s : ℝ => speed * s) speed t := by simpa using (hasDerivAt_id t).const_mul speed
  exact hasDerivAt_vec h1 (((h1.div_const 2).sin.const_mul (1 / 2)).const_mul r) (hasDerivAt_const t _)

theorem bend_mem {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc 0 (2 * Real.pi / speed)) : bend r t ∈ boxSet := by
  have h1 : speed * t ≤ 2 * Real.pi := by have := (le_div_iff₀ speed_pos).1 ht.2; linarith
  have h0 : 0 ≤ speed * t := mul_nonneg speed_pos.le ht.1
  have h2 := Real.pi_gt_three
  have h3 : |r * (1 / 2 * Real.sin (speed * t / 2))| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have h4 : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
    have h5 := Real.abs_sin_le_one (speed * t / 2)
    have h6 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    rw [h6]
    nlinarith [abs_nonneg r, abs_nonneg (Real.sin (speed * t / 2))]
  rw [abs_le] at h3
  refine ⟨⟨h0, h1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · change -Real.pi ≤ r * (1 / 2 * Real.sin (speed * t / 2)); linarith
  · change r * (1 / 2 * Real.sin (speed * t / 2)) ≤ Real.pi; linarith
  · change 0 ≤ Real.pi / 2; linarith
  · change Real.pi / 2 ≤ Real.pi; linarith

theorem continuous_bend : Continuous fun q : ℝ × ℝ => bend q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun q : ℝ × ℝ => speed * q.2; fun_prop
  · change Continuous fun q : ℝ × ℝ => q.1 * (1 / 2 * Real.sin (speed * q.2 / 2)); fun_prop
  · exact continuous_const

theorem contDiff_bend (r : ℝ) : ContDiff ℝ ∞ (bend r) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun t : ℝ => speed * t; fun_prop
  · change ContDiff ℝ ∞ fun t : ℝ => r * (1 / 2 * Real.sin (speed * t / 2)); fun_prop
  · exact contDiff_const

theorem bend_start (r : ℝ) : bend r 0 = bend 0 0 := by simp [bend]

theorem bend_end (r : ℝ) : bend r (2 * Real.pi / speed) = bend 0 (2 * Real.pi / speed) := by
  have h : speed * (2 * Real.pi / speed) = 2 * Real.pi := mul_div_cancel₀ _ speed_pos.ne'
  simp [bend, h]

theorem piecewiseSmooth_of_contDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → F}
    (hf : ContDiff ℝ ∞ f) : PiecewiseSmooth T f :=
  ⟨fun _ _ => ⟨f, hf, Filter.Eventually.of_forall fun _ => rfl⟩,
    fun _ _ => ⟨f, hf, Filter.Eventually.of_forall fun _ => rfl⟩⟩

theorem isLine_bend {P : Plasma} (h : P.IsTestBox) : P.IsLine (bend 0) (2 * Real.pi / speed) := by
  have hs := speed_pos
  have hT : speed * (2 * Real.pi / speed) = 2 * Real.pi := mul_div_cancel₀ _ hs.ne'
  have hcar : P.region.carrier = boxSet := by rw [h.region_eq]; rfl
  have hheld : P.region.held = testBox.held := by rw [h.region_eq]
  have hmem : ∀ t ∈ Icc 0 (2 * Real.pi / speed), bend 0 t ∈ boxSet := fun t ht => bend_mem ⟨le_rfl, zero_le_one⟩ ht
  have hT0 : 0 < 2 * Real.pi / speed := div_pos Real.two_pi_pos hs
  refine ⟨hT0, fun t ht => hcar ▸ hmem t ht, fun t ht => ?_, fun t ht hh => ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [h.field_eq _ (hcar ▸ hmem t ht), testField_bend_zero]
    simpa using (hasDerivAt_bend 0 t).hasDerivWithinAt
  · rw [hheld] at hh
    have h1 : 0 < speed * t := mul_pos hs ht.1
    have h2 : speed * t < 2 * Real.pi := by have := (lt_div_iff₀ hs).1 ht.2; linarith
    have h3 : (speed * t = 0 ∨ speed * t = 2 * Real.pi ∨ (0 : ℝ) * (1 / 2 * Real.sin (speed * t / 2)) = -Real.pi
      ∨ (0 : ℝ) * (1 / 2 * Real.sin (speed * t / 2)) = Real.pi) := hh.2
    rw [zero_mul] at h3
    have := Real.pi_pos
    rcases h3 with h3 | h3 | h3 | h3 <;> linarith
  · rw [hheld]
    exact ⟨hmem 0 ⟨le_rfl, hT0.le⟩, Or.inl (by simp [bend])⟩
  · rw [hheld]
    exact ⟨hmem _ ⟨hT0.le, le_rfl⟩, Or.inr (Or.inl (by simp [bend, hT]))⟩

theorem isCompetitor_bend {P : Plasma} (h : P.IsTestBox) :
    P.IsCompetitor (bend 0) (2 * Real.pi / speed) (bend 1) fun _ => 1 := by
  have hcar : P.region.carrier = boxSet := by rw [h.region_eq]; rfl
  refine ⟨⟨bend, continuous_bend.continuousOn, fun r hr t ht => hcar ▸ bend_mem hr ht, fun t _ => ⟨rfl, rfl⟩,
    fun r _ => ⟨?_, fun _ => bend_start r⟩⟩, piecewiseSmooth_of_contDiff (contDiff_bend 1),
    piecewiseSmooth_of_contDiff contDiff_const, 1, one_pos, 1, fun t _ => ⟨le_rfl, le_rfl⟩⟩
  rw [bend_end r, bend_start r]

/-- The bound of the integrand of the energy. -/
theorem integrand_le (θ : ℝ) : (9 / 2 * (1 / 16 * Real.cos θ ^ 2)
      - (9 / 4 - 2 * Real.cos (1 / 2 * Real.sin θ) - 1 / 4 * Real.cos (1 / 2 * Real.sin θ) ^ 2)) / 2
    ≤ -(3 / 640) + 93 / 640 * Real.cos (2 * θ) := by
  have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hc1 := Real.sin_sq_add_cos_sq θ
  have hc2 := Real.cos_two_mul θ
  set y := (1 / 2 * Real.sin θ) with hy
  set u := Real.cos y with hu
  have hy2 : y ^ 2 = 1 / 4 * Real.sin θ ^ 2 := by rw [hy]; ring
  have hy3 : y ^ 2 ≤ 1 / 4 := by rw [hy2]; linarith
  have hy1 : |y| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; linarith
  have h1 := Real.cos_bound hy1
  rw [← hu, abs_le] at h1
  have h2 : |y| ^ 4 = y ^ 2 * y ^ 2 := by
    rw [show |y| ^ 4 = |y| ^ 2 * |y| ^ 2 by ring, sq_abs]
  rw [h2] at h1
  have h3 : 1 - y ^ 2 / 2 ≤ u := Real.one_sub_sq_div_two_le_cos
  have h4 : y ^ 2 * (187 / 384) ≤ 1 - u := by nlinarith [h1.2, sq_nonneg y]
  have h5 : 1 - u ≤ 1 / 8 := by linarith
  have h6 : 6 / 5 * y ^ 2 ≤ (1 - u) * (9 + u) / 4 := by nlinarith [sq_nonneg y]
  have h7 : 9 / 4 - 2 * u - 1 / 4 * u ^ 2 = (1 - u) * (9 + u) / 4 := by ring
  rw [h7, hc2]
  nlinarith

end TestBox

open TestBox in
/-- **Proposition 18**, first part. For a plasma in equilibrium with this field in the box, with uniform pressure and without
gravity, there are a field line and an admitted curve with negative energy. -/
theorem testBox_not_lineStable {P : Plasma} (hP : P.IsEquilibrium) (h : P.IsTestBox) :
    ∃ c T, P.IsLine c T ∧ ∃ x J, P.IsCompetitor c T x J ∧ P.lineEnergy c T x J < 0 := by
  have _ := hP
  have hs := speed_pos
  have hT0 : 0 < 2 * Real.pi / speed := div_pos Real.two_pi_pos hs
  have hcar : P.region.carrier = boxSet := by rw [h.region_eq]; rfl
  refine ⟨bend 0, 2 * Real.pi / speed, isLine_bend h, bend 1, fun _ => 1, isCompetitor_bend h, ?_⟩
  have h1 : P.lineEnergy (bend 0) (2 * Real.pi / speed) (bend 1) (fun _ => 1)
      = ∫ t in (0 : ℝ)..2 * Real.pi / speed, (9 / 2 * (1 / 16 * Real.cos (speed * t / 2) ^ 2)
        - (9 / 4 - 2 * Real.cos (1 / 2 * Real.sin (speed * t / 2))
          - 1 / 4 * Real.cos (1 / 2 * Real.sin (speed * t / 2)) ^ 2)) / 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT0.le] at ht
    have hc := hcar ▸ bend_mem ⟨le_rfl, zero_le_one⟩ ht
    have hx := hcar ▸ bend_mem ⟨zero_le_one, le_rfl⟩ ht
    have e1 : ‖P.field (bend 0 t)‖ ^ 2 = 9 / 2 := by
      rw [h.field_eq _ hc, testField_bend_zero, norm_sq_vec, speed_sq]; norm_num
    have e2 : ‖P.field (bend 1 t)‖ ^ 2 = 9 / 4 + 2 * Real.cos (1 / 2 * Real.sin (speed * t / 2))
        + 1 / 4 * Real.cos (1 / 2 * Real.sin (speed * t / 2)) ^ 2 := by
      rw [h.field_eq _ hx, bend, one_mul, norm_sq_testField_mid]
    have e3 : ‖deriv (bend 1) t‖ ^ 2 = 9 / 2 + 9 / 2 * (1 / 16 * Real.cos (speed * t / 2) ^ 2) := by
      rw [(hasDerivAt_bend 1 t).deriv, norm_sq_vec]
      linear_combination (1 + 1 / 16 * Real.cos (speed * t / 2) ^ 2) * speed_sq
    simp only [Plasma.w, Plasma.totalPressure, e1, e2, e3, h.forceFree.1 _ hx _ hc, h.forceFree.2 _ hx _ hc]
    ring
  have h2 : ∫ t in (0 : ℝ)..2 * Real.pi / speed, (-(3 / 640) + 93 / 640 * Real.cos (speed * t))
      = -(3 / 640) * (2 * Real.pi / speed) := by
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hs.ne',
      mul_div_cancel₀ _ hs.ne', mul_zero, integral_cos, Real.sin_two_pi, Real.sin_zero, intervalIntegral.integral_const]
    simp
    ring
  rw [h1]
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_on hT0.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_) (h2.trans_lt ?_)
  · have h3 := integrand_le (speed * t / 2)
    rwa [show 2 * (speed * t / 2) = speed * t by ring] at h3
  · nlinarith

namespace TestBox

/-! ### The free walls -/

theorem frontier_of_height {p : Space} (hp : p ∈ boxSet) (h : p 2 = 0 ∨ p 2 = Real.pi) : p ∈ frontier boxSet :=
  mem_frontier_boxSet.2 ⟨hp, 2, by simpa [lo, hi] using h⟩

/-- A motion does not change the height of a point of the lower or upper wall. -/
theorem motion_height_wall {Y : ℝ → Space → Space} (hY : testBox.IsMotion Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : Space} (hp : p ∈ boxSet) (hw : p 2 = 0 ∨ p 2 = Real.pi) : Y t p 2 = p 2 := by
  by_cases hh : p ∈ testBox.held
  · rw [(hY.isPlasmaMap t ht).held p hh]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hT : MapsTo (fun s => Y s p 2) (Icc 0 1) ({0, Real.pi} : Set ℝ) := by
    intro s hs
    have hm := hY.isPlasmaMap s hs
    have h1 : Y s p ∈ frontier boxSet :=
      (hY.mem_frontier_iff testBox_isRegular isCompact_boxSet hs hp).2 (frontier_of_height hp hw)
    have h2 : Y s p ∉ testBox.held := fun h3 => by
      have h4 := hm.bijOn.injOn (hm.bijOn.mapsTo hp) hp (hm.held _ h3)
      exact hh (h4 ▸ h3)
    exact height_of_frontier h1 h2
  have hc : ContinuousOn (fun s => Y s p 2) (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => Y s p) (Icc 0 1) :=
      hY.smooth.continuousOn.comp (f := fun s : ℝ => (s, p)) (by fun_prop) fun s hs => ⟨hs, hp⟩
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn h1
  obtain ⟨r, -, hr⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo (toFinite _).isDiscrete hc hT ⟨0, by simp⟩
  have h1 : Y t p 2 = r := hr ht
  have h2 : Y 0 p 2 = r := hr h0
  rw [h1, ← h2, hY.start p hp]

theorem motion_height_iff {Y : ℝ → Space → Space} (hY : testBox.IsMotion Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : Space} (hp : p ∈ boxSet) {r : ℝ} (hr : r = 0 ∨ r = Real.pi) : Y t p 2 = r ↔ p 2 = r := by
  constructor
  · intro h
    have hm := hY.isPlasmaMap t ht
    have h1 : Y t p ∈ frontier boxSet := frontier_of_height (hm.bijOn.mapsTo hp) (by rw [h]; exact hr)
    have h2 := (hY.mem_frontier_iff testBox_isRegular isCompact_boxSet ht hp).1 h1
    by_cases hh : p ∈ testBox.held
    · rwa [hm.held p hh] at h
    · rwa [motion_height_wall hY ht hp (height_of_frontier h2 hh)] at h
  · intro h
    rw [motion_height_wall hY ht hp (by rw [h]; exact hr), h]

/-- The points inside of the four sides are dense in the lower and in the upper wall. -/
theorem mem_closure_wall {r : ℝ} (hr : r = 0 ∨ r = Real.pi) {p : Space} (hp : p ∈ boxSet) (hpr : p 2 = r)
    {g : Space → ℝ} (hg : ∀ x, g x = 0 ↔ x 2 = r) :
    p ∈ closure {q | q ∈ boxSet ∧ g q = 0 ∧ ∀ᶠ x in 𝓝 q, g x = 0 → x ∈ boxSet} := by
  have hlo : ∀ k, IsOpen {p : Space | lo k < p k} := fun k => isOpen_lt continuous_const (by fun_prop)
  have hhi : ∀ k, IsOpen {p : Space | p k < hi k} := fun k => isOpen_lt (by fun_prop) continuous_const
  have hO : IsOpen {p : Space | (lo 0 < p 0 ∧ p 0 < hi 0) ∧ lo 1 < p 1 ∧ p 1 < hi 1} :=
    ((hlo 0).inter (hhi 0)).inter ((hlo 1).inter (hhi 1))
  have hin : ∀ x : Space, (lo 0 < x 0 ∧ x 0 < hi 0) ∧ lo 1 < x 1 ∧ x 1 < hi 1 → x 2 = r → x ∈ boxSet := by
    intro x hx hxr
    have h1 : 0 ≤ x 2 ∧ x 2 ≤ Real.pi := by
      have := Real.pi_pos
      rw [hxr]
      rcases hr with h | h <;> rw [h] <;> constructor <;> linarith
    refine mem_boxSet.2 fun k => ?_
    fin_cases k
    · exact ⟨hx.1.1.le, hx.1.2.le⟩
    · exact ⟨hx.2.1.le, hx.2.2.le⟩
    · simpa [lo, hi] using h1
  let m : Space := !₂[(lo 0 + hi 0) / 2, (lo 1 + hi 1) / 2, r]
  refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ p m))
  rintro q ⟨s, t, hs, ht, hst, rfl⟩
  have hb := mem_boxSet.1 hp
  have h2 : (s • p + t • m) 2 = r := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpr]
    change s * r + t * r = r
    rw [← add_mul, hst, one_mul]
  have h3 : ∀ k : Fin 3, m k = (lo k + hi k) / 2 → lo k < (s • p + t • m) k ∧ (s • p + t • m) k < hi k := by
    intro k hk
    have h4 := hb k
    have h5 := lo_lt_hi k
    have hs' : s = 1 - t := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hk]
    subst hs'
    constructor
    · nlinarith [mul_nonneg hs.le (sub_nonneg.2 h4.1), mul_pos ht (sub_pos.2 h5)]
    · nlinarith [mul_nonneg hs.le (sub_nonneg.2 h4.2), mul_pos ht (sub_pos.2 h5)]
  have h6 : s • p + t • m ∈ {p : Space | (lo 0 < p 0 ∧ p 0 < hi 0) ∧ lo 1 < p 1 ∧ p 1 < hi 1} := ⟨h3 0 rfl, h3 1 rfl⟩
  refine ⟨hin _ h6 h2, (hg _).2 h2, ?_⟩
  filter_upwards [hO.mem_nhds h6] with x hx hgx
  exact hin x hx ((hg x).1 hgx)

/-- The lower and the upper wall are free walls. -/
theorem isFreeWall {P : Plasma} (h : P.IsTestBox) {r σ : ℝ} (hr : r = 0 ∨ r = Real.pi) (hσ : σ ≠ 0) :
    P.IsFreeWall fun a => σ * (a 2 - r) := by
  have hcar : P.region.carrier = boxSet := by rw [h.region_eq]; rfl
  have hg : ∀ x : Space, σ * (x 2 - r) = 0 ↔ x 2 = r := fun x => by
    rw [mul_eq_zero, or_iff_right hσ, sub_eq_zero]
  have hd : ∀ p v : Space, fderiv ℝ (fun a : Space => σ * (a 2 - r)) p v = σ * v 2 := by
    intro p v
    rw [(((hasFDerivAt_apply 2 p).sub_const r).const_mul σ).fderiv]
    rfl
  refine ⟨by fun_prop, ?_, ?_, ?_⟩
  · intro Y hY t ht p hp
    rw [h.region_eq] at hY hp
    rw [hg, hg]
    exact motion_height_iff hY ht hp hr
  · intro p hp hgp
    refine ⟨fun h0 => hσ ?_, ?_⟩
    · have h1 := hd p (EuclideanSpace.single 2 1)
      rw [h0] at h1
      simpa using h1.symm
    · rw [hd, h.field_eq p hp, testField_tangent (by rw [(hg p).1 hgp]; exact hr), mul_zero]
  · intro p hp hgp
    rw [hcar] at hp ⊢
    exact mem_closure_wall hr hp ((hg p).1 hgp) hg

/-! ### The vector product near the walls -/

theorem norm_single (k : Fin 3) (r : ℝ) : ‖(EuclideanSpace.single k r : Space)‖ = |r| :=
  PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) k r

theorem norm_cross_le (u v : Space) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, cross]
  simp
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

theorem cross_sub_right (u v w : Space) : cross u (v - w) = cross u v - cross u w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem cross_single_eq_zero {k : Fin 3} {σ : ℝ} {u : Space} (hu : ∀ j, j ≠ k → u j = 0) :
    cross (EuclideanSpace.single k σ) u = 0 := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [cross, hu]

/-- The six functions that describe the box: `p k - lo k` and `hi k - p k`. -/
@[expose] noncomputable def side (i : Fin 3 × Bool) (p : Space) : ℝ := bif i.2 then hi i.1 - p i.1 else p i.1 - lo i.1

theorem mem_boxSet_iff_side {p : Space} : p ∈ boxSet ↔ ∀ i, 0 ≤ side i p := by
  rw [mem_boxSet]
  constructor
  · rintro h ⟨k, b⟩
    cases b
    · exact sub_nonneg.2 (h k).1
    · exact sub_nonneg.2 (h k).2
  · exact fun h k => ⟨sub_nonneg.1 (h (k, false)), sub_nonneg.1 (h (k, true))⟩

theorem contDiff_side (i : Fin 3 × Bool) : ContDiff ℝ 1 (side i) := by
  obtain ⟨k, b⟩ := i
  cases b
  · change ContDiff ℝ 1 fun p : Space => p k - lo k; fun_prop
  · change ContDiff ℝ 1 fun p : Space => hi k - p k; fun_prop

theorem gradient_side (i : Fin 3 × Bool) (p : Space) :
    ∇ (side i) p = EuclideanSpace.single i.1 (bif i.2 then -1 else 1) := by
  obtain ⟨k, b⟩ := i
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  cases b
  · have h : HasFDerivAt (side (k, false)) _ p := (hasFDerivAt_apply k p).sub_const (lo k)
    rw [h.fderiv]
    simp [EuclideanSpace.inner_single_left]
  · have h : HasFDerivAt (side (k, true)) _ p := (hasFDerivAt_apply k p).const_sub (hi k)
    rw [h.fderiv]
    simp [EuclideanSpace.inner_single_left]

theorem side_eq_zero {i : Fin 3 × Bool} {p : Space} (h : side i p = 0) : p i.1 = lo i.1 ∨ p i.1 = hi i.1 := by
  obtain ⟨k, b⟩ := i
  cases b
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h).symm

theorem volume_side (i : Fin 3 × Bool) : volume {p | p ∈ boxSet ∧ side i p = 0} = 0 :=
  measure_mono_null (fun _ hp => mem_frontier_boxSet.2 ⟨hp.1, i.1, side_eq_zero hp.2⟩) (convex_boxSet.addHaar_frontier _)

/-- The nearest point on the side `i`. -/
theorem exists_foot (i : Fin 3 × Bool) {p : Space} (hp : p ∈ boxSet) :
    ∃ q ∈ boxSet, side i q = 0 ∧ ‖p - q‖ = side i p := by
  obtain ⟨k, b⟩ := i
  have h := mem_boxSet.1 hp
  have h1 := lo_lt_hi k
  have key : ∀ r ∈ Icc (lo k) (hi k), p + EuclideanSpace.single k (r - p k) ∈ boxSet := by
    intro r hr
    refine mem_boxSet.2 fun j => ?_
    by_cases hj : j = k
    · subst hj; simpa using hr
    · simpa [hj] using h j
  cases b
  · refine ⟨_, key (lo k) ⟨le_rfl, h1.le⟩, by simp [side], ?_⟩
    simp only [sub_add_cancel_left, norm_neg, norm_single, side, Bool.cond_false]
    rw [abs_of_nonpos (by linarith [(h k).1])]; ring
  · refine ⟨_, key (hi k) ⟨h1.le, le_rfl⟩, by simp [side], ?_⟩
    simp only [sub_add_cancel_left, norm_neg, norm_single, side, Bool.cond_true]
    rw [abs_of_nonneg (by linarith [(h k).2])]

/-- A smooth field without tangential component on the walls has a tangential component of the order of the distance. -/
theorem exists_cross_le {a : Space → Space} (ha : SmoothUpTo boxSet a)
    (hw : ∀ k, ∀ p ∈ boxSet, (p k = lo k ∨ p k = hi k) → ∀ j, j ≠ k → a p j = 0) :
    ∃ C, ∀ i, ∀ p ∈ boxSet, ‖cross (∇ (side i) p) (a p)‖ ≤ C * side i p := by
  obtain ⟨M, hM⟩ := isCompact_boxSet.exists_bound_of_continuousOn ha.continuousOn_fderiv
  refine ⟨M, fun i p hp => ?_⟩
  obtain ⟨q, hq, hq0, hpq⟩ := exists_foot i hp
  have h1 := convex_boxSet.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := a)
    (fun x hx => ha.differentiableAt hx) hM hq hp
  have h2 : cross (∇ (side i) p) (a q) = 0 := by
    rw [gradient_side]
    exact cross_single_eq_zero (hw i.1 q hq (side_eq_zero hq0))
  have h3 : cross (∇ (side i) p) (a p) = cross (∇ (side i) p) (a p - a q) := by rw [cross_sub_right, h2, sub_zero]
  have h4 : ‖∇ (side i) p‖ = 1 := by
    rw [gradient_side, norm_single]
    cases i.2 <;> simp
  rw [h3]
  refine (norm_cross_le _ _).trans ?_
  rw [h4, one_mul, ← hpq]
  exact h1

/-! ### The vector potential of the field -/

theorem curl_const_smul {F : Space → Space} {a : Space} (hF : DifferentiableAt ℝ F a) (κ : ℝ) :
    curl (fun x => κ • F x) a = κ • curl F a := by
  have h : fderiv ℝ (fun x => κ • F x) a = κ • fderiv ℝ F a := fderiv_fun_const_smul hF κ
  ext i
  fin_cases i <;> simp [curl, h] <;> ring

/-- The vector potential `B₀/√2`. -/
@[expose] noncomputable def testPotential (a : Space) : Space := (√2)⁻¹ • testField a

theorem contDiff_testPotential : ContDiff ℝ ∞ testPotential := contDiff_testField.const_smul _

theorem curl_testPotential (a : Space) : curl testPotential a = testField a := by
  have h := curl_const_smul (differentiableAt_testField a) (√2)⁻¹
  rw [(curl_testField a).1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h
  exact h

theorem continuousOn_curl {D : Set Space} {a : Space → Space} (ha : SmoothUpTo D a) : ContinuousOn (curl a) D := by
  have h1 : ∀ (v : Space) (i : Fin 3), ContinuousOn (fun p => fderiv ℝ a p v i) D := fun v i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      (ha.continuousOn_fderiv.clm_apply continuousOn_const)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact (h1 _ _).sub (h1 _ _)
  · exact (h1 _ _).sub (h1 _ _)
  · exact (h1 _ _).sub (h1 _ _)

end TestBox

open TestBox in
/-- **Proposition 18**, second part. Every such equilibrium is nevertheless an absolute minimum of the potential energy among
all states that ideal motion can reach. -/
theorem testBox_isMinimum {P : Plasma} (hP : P.IsEquilibrium) (h : P.IsTestBox) : P.IsMinimum := by
  intro X hX
  have hcar : P.region.carrier = boxSet := by rw [h.region_eq]; rfl
  have hcell : P.region.cell = boxSet := by rw [h.region_eq]; rfl
  have hper : P.region.periods = ⊥ := by rw [h.region_eq]; rfl
  have hheld : P.region.held = testBox.held := by rw [h.region_eq]
  have hb : Bornology.IsBounded P.region.cell := by rw [hcell]; exact isCompact_boxSet.isBounded
  have hfield : ∀ p ∈ boxSet, P.field p = testField p := fun p hp => h.field_eq p (hcar ▸ hp)
  -- the vector potential of the change of the field
  obtain ⟨a, ha, hXa, ha0, hfree, hhel⟩ := exists_frozen_potential hP.toIsBalanced hper (hcar ▸ isCompact_boxSet)
    contDiff_testPotential (fun p hp => (curl_testPotential p).trans (h.field_eq p hp).symm) hX
  rw [hcar] at ha hXa hfree hhel
  have hw : ∀ k, ∀ p ∈ boxSet, (p k = lo k ∨ p k = hi k) → ∀ j, j ≠ k → a p j = 0 := by
    intro k p hp hk j hj
    by_cases hk2 : k = 2
    · subst hk2
      have hr : p 2 = 0 ∨ p 2 = Real.pi := by simpa [lo, hi] using hk
      have h1 := hfree _ (isFreeWall h hr one_ne_zero) p hp (by simp) (EuclideanSpace.single j 1) (by
        have h2 := ((hasFDerivAt_apply 2 p).sub_const (p 2)).const_mul 1
        rw [h2.fderiv]
        simp [hj.symm])
      simpa [EuclideanSpace.inner_single_right] using h1
    · have h1 : p ∈ P.region.held := by
        rw [hheld, mem_held]
        refine ⟨hp, ?_⟩
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
        · exact absurd rfl hk2
      rw [ha0 p h1]; rfl
  -- the inequality for the curl
  have hcurl := curl_inequality ha
    (fun p hp hk => ⟨hw 0 p hp (by simpa [lo, hi] using hk) 1 (by decide),
      hw 0 p hp (by simpa [lo, hi] using hk) 2 (by decide)⟩)
    (fun p hp hk => ⟨hw 1 p hp (by simpa [lo, hi] using hk) 0 (by decide),
      hw 1 p hp (by simpa [lo, hi] using hk) 2 (by decide)⟩)
    (fun p hp hk => ⟨hw 2 p hp (by simpa [lo, hi] using hk) 0 (by decide),
      hw 2 p hp (by simpa [lo, hi] using hk) 1 (by decide)⟩)
  -- the curl is symmetric
  have cA : Continuous testPotential := contDiff_testPotential.continuous
  have cB : Continuous testField := contDiff_testField.continuous
  have cd := continuousOn_curl ha
  have ca := ha.continuousOn
  have hsymm : ∫ p in boxSet, inner ℝ (curl a p) (testPotential p) = ∫ p in boxSet, inner ℝ (a p) (testField p) := by
    have h1 := integral_inner_curl_comm isCompact_boxSet contDiff_side (fun p => mem_boxSet_iff_side) volume_side ha
      (contDiff_testPotential.of_le (by simp)).contDiffOn (c := testPotential) (by
        obtain ⟨M₁, h1⟩ := isCompact_boxSet.exists_bound_of_continuousOn cA.continuousOn
        obtain ⟨M₂, h2⟩ := isCompact_boxSet.exists_bound_of_continuousOn cB.continuousOn
        refine ⟨max M₁ M₂, fun p hp => ?_⟩
        have hpD := mem_boxSet_iff_side.2 fun i => (hp i).le
        rw [curl_testPotential]
        exact ⟨(h1 p hpD).trans (le_max_left _ _), (h2 p hpD).trans (le_max_right _ _)⟩) (exists_cross_le ha hw)
    simpa only [curl_testPotential] using h1
  have hint : ∀ {f : Space → ℝ}, ContinuousOn f boxSet → IntegrableOn f boxSet := fun hf =>
    hf.integrableOn_compact isCompact_boxSet
  have hm : MeasurableSet boxSet := isCompact_boxSet.isClosed.measurableSet
  have e1 : ∫ p in boxSet, inner ℝ (a p) (P.field p + curl a p)
      = (∫ p in boxSet, inner ℝ (a p) (testField p)) + ∫ p in boxSet, inner ℝ (a p) (curl a p) := by
    rw [← integral_add (hint (ca.inner cB.continuousOn)) (hint (ca.inner cd))]
    refine setIntegral_congr_fun hm fun p hp => ?_
    simp only [hfield p hp, inner_add_right]
  have e2 : ∫ p in boxSet, inner ℝ (testPotential p) (curl a p) = ∫ p in boxSet, inner ℝ (a p) (testField p) := by
    rw [← hsymm]
    exact setIntegral_congr_fun hm fun p _ => real_inner_comm _ _
  -- the magnetic energy
  have m1 : P.magneticEnergy X = ∫ p in boxSet, ‖P.field p + curl a p‖ ^ 2 / 2 := by
    have h1 := hP.toIsBalanced.magneticEnergy_eq hb hper hX.1 (B := fun p => P.field p + curl a p)
      (hP.smooth_field.continuousOn.add (hcar ▸ cd)) (hcar ▸ hXa)
    rwa [hcar] at h1
  have m2 : P.magneticEnergy id = ∫ p in boxSet, ‖P.field p‖ ^ 2 / 2 := by
    have h1 := hP.toIsBalanced.magneticEnergy_eq hb hper P.region.isPlasmaMap_id (B := P.field)
      hP.smooth_field.continuousOn (fun p _ => by simp [ContinuousLinearMap.det])
    rwa [hcar] at h1
  have m3 : P.magneticEnergy X - P.magneticEnergy id
      = 1 / 2 * (∫ p in boxSet, ‖curl a p‖ ^ 2) + √2 * ∫ p in boxSet, inner ℝ (testPotential p) (curl a p) := by
    have c1 : ContinuousOn P.field boxSet := hcar ▸ hP.smooth_field.continuousOn
    have i1 : IntegrableOn (fun p => ‖P.field p + curl a p‖ ^ 2 / 2) boxSet :=
      hint (((c1.add cd).norm.pow 2).div_const 2)
    have i2 : IntegrableOn (fun p => ‖P.field p‖ ^ 2 / 2) boxSet := hint ((c1.norm.pow 2).div_const 2)
    have i3 : IntegrableOn (fun p => 1 / 2 * ‖curl a p‖ ^ 2) boxSet :=
      hint (continuousOn_const.mul (cd.norm.pow 2))
    have i4 : IntegrableOn (fun p => √2 * inner ℝ (testPotential p) (curl a p)) boxSet :=
      hint (continuousOn_const.mul (cA.continuousOn.inner cd))
    rw [m1, m2, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i3 i4]
    refine setIntegral_congr_fun hm fun p hp => ?_
    have h1 : √2 * inner ℝ (testPotential p) (curl a p) = inner ℝ (testField p) (curl a p) := by
      rw [testPotential, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp only [h1, hfield p hp, norm_add_sq_real]
    ring
  have m4 := hP.magneticEnergy_sub_le hb h.forceFree hX.1
  rw [e1, ← e2] at hhel
  have hs : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h5 := mul_le_mul_of_nonneg_left (le_abs_self (∫ p in boxSet, inner ℝ (a p) (curl a p))) hs
  have h6 : √2 * (2 * ∫ p in boxSet, inner ℝ (testPotential p) (curl a p))
      = -(√2 * ∫ p in boxSet, inner ℝ (a p) (curl a p)) := by
    rw [← mul_neg]; congr 1; linarith
  linarith

end PlasmaEnergy
