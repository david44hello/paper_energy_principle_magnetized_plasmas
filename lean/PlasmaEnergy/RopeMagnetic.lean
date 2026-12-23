-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Rope
public import PlasmaEnergy.Curl

public section

/-!
# Theorem 13 for the magnetic field alone

Whether a field has the least energy among the fields with the same connections depends on the region and on the field
only. So the first part of Theorem 13 (a) and part (b) need no condition on the gas.
-/

open scoped ContDiff Gradient Topology
open MeasureTheory Set

namespace PlasmaEnergy

variable {P : Plasma} {R L : ℝ} {Q b : ℝ → ℝ}

namespace RopeMagnetic

/-! ### The property depends on the field in the closed region only -/

theorem isLine_congr {P P' : Plasma} (hr : P'.region = P.region)
    (hf : ∀ a ∈ P.region.carrier, P'.field a = P.field a) {c : ℝ → Space} {T : ℝ} (h : P.IsLine c T) :
    P'.IsLine c T := by
  refine ⟨h.pos, ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [hr]; exact h.mem
  · rw [hf _ (h.mem t ht)]; exact h.hasDerivWithinAt t ht
  · rw [hr]; exact h.inner_notMem_held
  · rw [hr]; exact h.ends

theorem isTiedLine_congr {P P' : Plasma} (hr : P'.region = P.region)
    (hf : ∀ a ∈ P.region.carrier, P'.field a = P.field a) {c : ℝ → Space} {T : ℝ} (h : P.IsTiedLine c T) :
    P'.IsTiedLine c T := by
  refine ⟨isLine_congr hr hf h.1, ?_⟩
  rw [hr]; exact h.2

theorem hasSameConnections_congr {P P' : Plasma} (hr : P'.region = P.region)
    (hf : ∀ a ∈ closure P.region.carrier, P'.field a = P.field a) {B : Space → Space} (h : P.HasSameConnections B) :
    P'.HasSameConnections B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr]; exact h.smooth
  · rw [hr]; exact h.divergence_free
  · rw [hr]
    intro p hp g hg
    rw [hf p (frontier_subset_closure hp)]
    exact h.normal p hp g hg
  · have h0 := h.connects
    rw [← hr] at h0
    filter_upwards [h0] with a ha c T hc hac
    have hf' : ∀ x ∈ P'.region.carrier, P.field x = P'.field x := fun x hx =>
      (hf x (subset_closure (hr ▸ hx))).symm
    obtain ⟨c', T', h1, h2⟩ := ha c T (isTiedLine_congr hr.symm hf' hc) hac
    exact ⟨c', T', isTiedLine_congr (P := {P with region := P'.region, field := B}) (P' := {P' with field := B}) rfl
      (fun _ _ => rfl) h1, h2⟩

theorem isLeastField_of_eqOn {P P' : Plasma} (hr : P'.region = P.region)
    (hf : ∀ a ∈ closure P.region.carrier, P'.field a = P.field a) (h : P.IsLeastField) : P'.IsLeastField := by
  intro B hB
  have hf' : ∀ a ∈ closure P'.region.carrier, P.field a = P'.field a := by
    rw [hr]; exact fun a ha => (hf a ha).symm
  have h1 := h B (hasSameConnections_congr hr.symm hf' hB)
  have h2 : ∫ a in P.region.carrier, ‖P'.field a‖ ^ 2 = ∫ a in P.region.carrier, ‖P.field a‖ ^ 2 := by
    refine integral_congr_ae ?_
    have h3 : ∀ᵐ a ∂volume.restrict P.region.carrier, a ∈ closure P.region.carrier :=
      ae_mono (Measure.restrict_mono subset_closure le_rfl) (ae_restrict_mem isClosed_closure.measurableSet)
    filter_upwards [h3] with a ha
    rw [hf a ha]
  rw [hr, h2]
  exact h1

/-- Two plasmas in the same region whose fields agree in the closed region. -/
theorem isLeastField_iff_of_eqOn {P P' : Plasma} (hr : P'.region = P.region)
    (hf : ∀ a ∈ closure P.region.carrier, P'.field a = P.field a) : P'.IsLeastField ↔ P.IsLeastField := by
  refine ⟨isLeastField_of_eqOn hr.symm ?_, isLeastField_of_eqOn hr hf⟩
  rw [hr]; exact fun a ha => (hf a ha).symm

/-! ### Force-free fields -/

/-- A field that is parallel to its curl exerts no force. -/
theorem gradient_sq_of_cross {F : Space → Space} {a : Space} (hF : DifferentiableAt ℝ F a)
    (h : cross (curl F a) (F a) = 0) (p : ℝ) : ∇ (fun x => p + ‖F x‖ ^ 2 / 2) a = fderiv ℝ F a (F a) := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : HasFDerivAt (fun x => p + ‖F x‖ ^ 2 / 2) _ a := ((hF.hasFDerivAt.norm_sq).mul_const (2⁻¹)).const_add p
  have h2 : inner ℝ (∇ (fun x => p + ‖F x‖ ^ 2 / 2) a) v = fderiv ℝ (fun x => p + ‖F x‖ ^ 2 / 2) a v := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h3 := inner_curl_cross F a (F a) v
  have h4 : ∀ c u : Space, inner ℝ c (cross u v) = inner ℝ (cross c u) v := by
    intro c u
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [h4, h, inner_zero_left] at h3
  rw [h2, h1.fderiv]
  simp [real_inner_comm] at h3 ⊢
  linarith

end RopeMagnetic

/-- The property depends on the region and the field only. -/
theorem isLeastField_congr {P P' : Plasma} (hr : P'.region = P.region) (hf : P'.field = P.field) :
    P'.IsLeastField ↔ P.IsLeastField :=
  RopeMagnetic.isLeastField_iff_of_eqOn hr fun a _ => congrFun hf a

/-- If the field of a balanced plasma is force-free, `(∇ × B₀) × B₀ = 0`, the same field in the same region is in
equilibrium with a uniform pressure and without gravity. -/
theorem exists_isForceFree (hP : P.IsBalanced)
    (hB : ∀ a ∈ P.region.carrier, cross (curl P.field a) (P.field a) = 0) :
    ∃ P' : Plasma, P'.region = P.region ∧ P'.field = P.field ∧ P'.IsBalanced ∧ P'.IsForceFree := by
  refine ⟨{P with pressure := fun _ => 1, density := fun _ => 1, entropy := fun _ => 0, potential := fun _ => 0}, rfl, rfl,
    ⟨hP.region_regular, hP.smooth_field, contDiff_const.smoothUpTo _, contDiff_const.smoothUpTo _,
      contDiff_const.smoothUpTo _, contDiff_const.smoothUpTo _, ?_, fun _ _ => one_pos, hP.divergence_free, ?_,
      hP.tangent⟩, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
  · intro a ha p hp
    exact ⟨(hP.periodic a ha p hp).1, rfl, rfl, rfl, rfl⟩
  · intro a ha
    have h := RopeMagnetic.gradient_sq_of_cross (hP.smooth_field.differentiableAt ha) (hB a ha) 1
    change gradient (fun x => (1 : ℝ) + ‖P.field x‖ ^ 2 / 2) a - fderiv ℝ P.field a (P.field a)
      + (1 : ℝ) • gradient (fun _ : Space => (0 : ℝ)) a = 0
    rw [h, gradient_fun_const, smul_zero, add_zero, sub_self]

/-- **Theorem 13** (a), first part. Let the forces balance in a rope in a cylinder with `R`, `L > 0`, and let its field be
force-free, `(∇ × B₀) × B₀ = 0`. If its twist `|θ(r)| = |L Q(r)|` does not
increase with `r` and `|θ(0)| ≤ π`, the field has the least energy among all fields with the same connections. -/
theorem rope_isLeastField_of_curl (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced)
    (hB : ∀ a ∈ P.region.carrier, cross (curl P.field a) (P.field a) = 0) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) (h0 : |L * Q 0| ≤ Real.pi) : P.IsLeastField := by
  obtain ⟨P', h1, h2, h3, h4⟩ := exists_isForceFree hP hB
  have hr' : P'.IsRope R L Q b := ⟨h1.trans hr.region_eq, by rw [h1, h2]; exact hr.field_eq, hr.pos⟩
  exact (isLeastField_congr h1 h2).1 (rope_isLeastField hR hL h3 h4 hr' hmono h0)

namespace RopeMagnetic

/-! ### The cylinder -/

theorem isClosed_cylinder (R L : ℝ) : IsClosed (cylinder R L).carrier := by
  have h1 : IsClosed {a : Space | a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {a : Space | 0 ≤ a 2} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {a : Space | a 2 ≤ L} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem height_of_interior {a : Space} (ha : a ∈ interior (cylinder R L).carrier) : 0 < a 2 ∧ a 2 < L := by
  have h : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ) := fun t =>
    ⟨EuclideanSpace.single 2 t, by simp⟩
  have h1 : (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ) '' interior (cylinder R L).carrier ⊆ Icc 0 L := by
    rintro _ ⟨x, hx, rfl⟩
    exact (interior_subset hx).2
  have h2 := interior_maximal h1 ((EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).isOpenMap h _ isOpen_interior)
    ⟨a, ha, rfl⟩
  rwa [interior_Icc] at h2

theorem cylinder_isRegular (hR : 0 < R) (hL : 0 < L) : (cylinder R L).IsRegular where
  isClosed := isClosed_cylinder R L
  closure_interior := by
    have h1 : (interior (cylinder R L).carrier).Nonempty := by
      refine ⟨Rope.ray L (R / 2), interior_maximal ?_ (Rope.isOpen_inside R L) ?_⟩
      · exact fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp only [Rope.ray, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
        · simp [Rope.ray, hL]
        · simp [Rope.ray, hL]
    rw [(convex_cylinder R L).closure_interior_eq_closure_of_nonempty_interior h1, (isClosed_cylinder R L).closure_eq]
  volume_frontier := (convex_cylinder R L).addHaar_frontier _
  add_mem := by
    intro a ha p hp
    rw [show p = 0 from hp, add_zero]; exact ha
  countable_periods := by
    change ((⊥ : AddSubgroup Space) : Set Space).Countable
    simp
  measurableSet_cell := (isClosed_cylinder R L).measurableSet
  cell_subset := subset_rfl
  existsUnique_cell := by
    intro a ha
    exact ⟨0, ⟨zero_mem _, by rw [add_zero]; exact ha⟩, fun p hp => hp.1⟩
  isClosed_held := by
    have h1 : IsClosed {a : Space | a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : ∀ r : ℝ, IsClosed {a : Space | a 2 = r} := fun r => isClosed_eq (by fun_prop) continuous_const
    exact h1.inter ((h2 0).union (h2 L))
  held_subset := by
    intro a ha
    have h1 : a ∈ (cylinder R L).carrier := by
      rcases ha.2 with h | h
      · exact ⟨ha.1, h.ge, h.trans_le hL.le⟩
      · exact ⟨ha.1, hL.le.trans h.ge, h.le⟩
    rw [frontier, (isClosed_cylinder R L).closure_eq]
    refine ⟨h1, fun hi => ?_⟩
    have h2 := height_of_interior hi
    rcases ha.2 with h | h
    · exact h2.1.ne' h
    · exact h2.2.ne h
  held_add_mem := by
    intro a ha p hp
    rw [show p = 0 from hp, add_zero]; exact ha

/-- Through every point that is not held a line of the rope runs in both directions. -/
theorem exists_line_through (hR : 0 < R) (hL : 0 < L) (hr : P.IsRope R L Q b) {a : Space} (ha : a ∈ P.region.carrier)
    (hh : a ∉ P.region.held) : ∃ ε > 0, ∃ c : ℝ → Space, c 0 = a ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt c (P.field (c t)) t ∧ c t ∈ P.region.carrier := by
  obtain ⟨r, hrR, θ₀, t₀, ht₀, h⟩ := exists_helix hR hL hr ha
  have hl := isTiedLine_helix hR hL hr hrR θ₀
  have h1 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 => hh (by rw [← h, ← h0]; exact hl.2.1)
  have h2 : t₀ < L / b r := lt_of_le_of_ne ht₀.2 fun h0 => hh (by rw [← h, h0]; exact hl.2.2)
  refine ⟨min t₀ (L / b r - t₀), lt_min h1 (sub_pos.2 h2), fun t => helix r θ₀ (Q r * b r) (b r) (t₀ + t),
    by simp only [add_zero, h], fun t ht => ?_⟩
  have h3 : t₀ + t ∈ Ioo 0 (L / b r) :=
    ⟨by linarith [ht.1, min_le_left t₀ (L / b r - t₀)], by linarith [ht.2, min_le_right t₀ (L / b r - t₀)]⟩
  exact ⟨((hl.1.hasDerivWithinAt _ (Ioo_subset_Icc_self h3)).hasDerivAt (Icc_mem_nhds h3.1 h3.2)).comp_const_add t₀ t,
    hl.1.mem _ (Ioo_subset_Icc_self h3)⟩

/-! ### The field of Gold and Hoyle -/

/-- A component of the derivative along a coordinate axis. -/
theorem fderiv_single_apply {B : Space → Space} {a : Space} (hB : DifferentiableAt ℝ B a) (i j : Fin 3) {d : ℝ}
    (h : HasDerivAt (fun s : ℝ => B (a + s • EuclideanSpace.single i 1) j) d 0) :
    fderiv ℝ B a (EuclideanSpace.single i 1) j = d := by
  have h1 : HasDerivAt (fun s : ℝ => a + s • (EuclideanSpace.single i 1 : Space)) (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1 : Space)).const_add a
  have h2 : HasFDerivAt B (fderiv ℝ B a) (a + (0 : ℝ) • (EuclideanSpace.single i 1 : Space)) := by
    simpa using hB.hasFDerivAt
  exact (Rope.hasDerivAt_apply (h2.comp_hasDerivAt (0 : ℝ) h1) j).unique h

/-- The field of Gold and Hoyle is parallel to its curl. -/
theorem curl_goldHoyle (Bc q : ℝ) (a : Space) : curl (ropeField (fun _ => q) (goldHoyle Bc q)) a =
    (2 * q / (1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2))) • ropeField (fun _ => q) (goldHoyle Bc q) a := by
  have hd := ((Rope.contDiff_ropeField Bc q q).differentiable (by simp)) a
  have hs : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => Bc / (1 + q ^ 2 * ((u + s) ^ 2 + v ^ 2)))
      (-(Bc * (q ^ 2 * (2 * u))) / (1 + q ^ 2 * (u ^ 2 + v ^ 2)) ^ 2) 0 := by
    intro u v
    have h1 : HasDerivAt (fun s : ℝ => (u + s) ^ 2) (2 * u) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add u).fun_pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ => 1 + q ^ 2 * ((u + s) ^ 2 + v ^ 2)) (q ^ 2 * (2 * u)) 0 :=
      ((h1.add_const (v ^ 2)).const_mul (q ^ 2)).const_add 1
    exact ((hasDerivAt_const (0 : ℝ) Bc).fun_div h2 (by positivity)).congr_deriv (by simp)
  have hm : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => (u + s) * (q * (Bc / (1 + q ^ 2 * ((u + s) ^ 2 + v ^ 2)))))
      (q * (Bc / (1 + q ^ 2 * (u ^ 2 + v ^ 2))) +
        u * (q * (-(Bc * (q ^ 2 * (2 * u))) / (1 + q ^ 2 * (u ^ 2 + v ^ 2)) ^ 2))) 0 := by
    intro u v
    exact (((hasDerivAt_id (0 : ℝ)).const_add u).fun_mul ((hs u v).const_mul q)).congr_deriv (by simp)
  have h01 := fderiv_single_apply hd 0 1 ((hm (a 0) (a 1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [Rope.ropeField_apply]))
  have h02 := fderiv_single_apply hd 0 2 ((hs (a 0) (a 1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [Rope.ropeField_apply]))
  have h10 := fderiv_single_apply hd 1 0 ((hm (a 1) (a 0)).fun_neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [Rope.ropeField_apply, add_comm]))
  have h12 := fderiv_single_apply hd 1 2 ((hs (a 1) (a 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [Rope.ropeField_apply, add_comm]))
  have h2 : ∀ j : Fin 3, fderiv ℝ (ropeField (fun _ => q) (goldHoyle Bc q)) a (EuclideanSpace.single 2 1) j = 0 :=
    fun j => fderiv_single_apply hd 2 j ((hasDerivAt_const (0 : ℝ)
      (ropeField (fun _ => q) (goldHoyle Bc q) a j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Rope.ropeField_apply]))
  have hD : 0 < 1 + q ^ 2 * (a 0 ^ 2 + a 1 ^ 2) := by positivity
  rw [curl, h01, h02, h10, h12, h2 0, h2 1, add_comm (a 1 ^ 2), Rope.ropeField_apply]
  ext i
  fin_cases i
  · simp; field_simp
  · simp; field_simp
  · simp; field_simp; ring

theorem cross_smul_self (r : ℝ) (u : Space) : cross (r • u) u = 0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The rope with the field of Gold and Hoyle in balance, with a uniform pressure and without gravity. -/
theorem exists_balanced (g : Gas) (p₀ : ℝ) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (s₀ : ℝ) {Bc : ℝ} (q : ℝ) (hR : 0 < R) (hL : 0 < L)
    (hB : 0 < Bc) : ∃ P : Plasma, P.gas = g ∧ P.IsBalanced ∧ P.IsForceFree ∧ P.IsRope R L (fun _ => q) (goldHoyle Bc q) ∧
      (∀ a, P.pressure a = p₀) ∧ (∀ a, P.density a = ρ₀) ∧ ∀ a, P.entropy a = s₀ := by
  let P : Plasma :=
    { region := cylinder R L
      gas := g
      field := ropeField (fun _ => q) (goldHoyle Bc q)
      pressure := fun _ => p₀
      density := fun _ => ρ₀
      entropy := fun _ => s₀
      potential := fun _ => 0 }
  have hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q) := ⟨rfl, fun _ _ => rfl, fun s _ => div_pos hB (by positivity)⟩
  have hreg : P.region.IsRegular := cylinder_isRegular hR hL
  have hs := Rope.contDiff_ropeField Bc q q
  refine ⟨P, rfl, ⟨hreg, hs.smoothUpTo _, contDiff_const.smoothUpTo _, contDiff_const.smoothUpTo _,
    contDiff_const.smoothUpTo _, contDiff_const.smoothUpTo _, ?_, fun _ _ => hρ, fun a _ => Rope.trace_ropeField Bc q q a, ?_,
    fun a ha => exists_line_through hR hL hr (hreg.isClosed.frontier_subset ha.1) ha.2⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, hr, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro a _ p hp
    rw [show p = 0 from hp, add_zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro a _
    have h := gradient_sq_of_cross (hs.differentiable (by simp) a)
      (by rw [curl_goldHoyle]; exact cross_smul_self _ _) p₀
    change ∇ (fun x => p₀ + ‖ropeField (fun _ => q) (goldHoyle Bc q) x‖ ^ 2 / 2) a -
      fderiv ℝ (ropeField (fun _ => q) (goldHoyle Bc q)) a (ropeField (fun _ => q) (goldHoyle Bc q) a) +
      ρ₀ • ∇ (fun _ : Space => (0 : ℝ)) a = 0
    rw [h, gradient_fun_const, smul_zero, add_zero, sub_self]

end RopeMagnetic

/-- For every regular gas, every density `ρ₀ > 0` and every entropy there is a rope with the field of Gold and Hoyle in
equilibrium, with a uniform pressure and without gravity. -/
theorem exists_goldHoyle {g : Gas} (hg : g.IsRegular) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (s₀ : ℝ) {Bc : ℝ} (q : ℝ) (hR : 0 < R)
    (hL : 0 < L) (hB : 0 < Bc) : ∃ P : Plasma, P.gas = g ∧ P.IsEquilibrium ∧ P.IsForceFree ∧
      P.IsRope R L (fun _ => q) (goldHoyle Bc q) ∧ (∀ a, P.density a = ρ₀) ∧ ∀ a, P.entropy a = s₀ := by
  obtain ⟨P, rfl, hbal, hff, hr, hp, hd, hs⟩ :=
    RopeMagnetic.exists_balanced g (g.pressure (1 / ρ₀) s₀) hρ s₀ q hR hL hB
  refine ⟨P, rfl, ⟨hbal, hg, fun a _ => ?_, fun a _ => ?_⟩, hff, hr, hd, hs⟩
  · rw [hp]; exact hg.pressure_pos _ (one_div_pos.2 hρ) _
  · rw [hp, hd, hs]

/-- **Theorem 13** (b). The field of Gold and Hoyle in a cylinder, for `R`, `L`, `B_c > 0`, has the least energy among all
fields with the same connections if and only if its twist `θ = q L` is at most half a turn, `|θ| ≤ π`. -/
theorem goldHoyle_isLeastField {Bc q : ℝ} (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) : P.IsLeastField ↔ |q * L| ≤ Real.pi := by
  obtain ⟨P', -, hbal, hff, hr', -⟩ := RopeMagnetic.exists_balanced ⟨fun _ _ => 0⟩ 1 one_pos 0 q hR hL hB
  have h1 : P'.region = P.region := hr'.region_eq.trans hr.region_eq.symm
  rw [← goldHoyle_isLeastField_iff hR hL hB hbal hff hr']
  refine (RopeMagnetic.isLeastField_iff_of_eqOn h1 fun a ha => ?_).symm
  have h2 : a ∈ P.region.carrier := by
    rwa [← h1, hbal.region_regular.isClosed.closure_eq, h1] at ha
  rw [hr.field_eq a h2, hr'.field_eq a (h1 ▸ h2)]

end PlasmaEnergy
