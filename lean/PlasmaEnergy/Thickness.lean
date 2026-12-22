-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Tent
public import PlasmaEnergy.Ribbon

public section

/-!
# The thickness of the ribbon and the cutoff functions
-/

open scoped ContDiff Topology
open Set

namespace PlasmaEnergy

/-- The product of two oppositely oriented smooth steps is an even cutoff. -/
private theorem exists_even_step_cutoff {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, f (-x) = f x) ∧
      (∀ x, |x| ≤ a → f x = 1) ∧
      (∀ x, b ≤ |x| → f x = 0) ∧
      ∀ x, |deriv f x| ≤ 4 / (b - a) := by
  obtain ⟨θ, hθ, hθzero, hθone, hθmem, hθderiv⟩ :=
    exists_step (σ := (1 : ℝ)) (by norm_num)
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hinv : 0 ≤ 1 / (b - a) := le_of_lt (one_div_pos.mpr hgap)
  let u : ℝ → ℝ := fun x => (x + b) / (b - a)
  let v : ℝ → ℝ := fun x => (b - x) / (b - a)
  let f : ℝ → ℝ := fun x => θ (u x) * θ (v x)
  have hu_smooth : ContDiff ℝ ∞ u := by
    dsimp [u]
    fun_prop
  have hv_smooth : ContDiff ℝ ∞ v := by
    dsimp [v]
    fun_prop
  have hu (x : ℝ) : HasDerivAt u (1 / (b - a)) x := by
    simpa [u] using
      (((hasDerivAt_id x).add_const b).div_const (b - a))
  have hv (x : ℝ) : HasDerivAt v (-1 / (b - a)) x := by
    simpa [v] using
      (((hasDerivAt_id x).const_sub b).div_const (b - a))
  have hθdiff : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hdf (x : ℝ) :
      HasDerivAt f
        ((deriv θ (u x) * (1 / (b - a))) * θ (v x) +
          θ (u x) * (deriv θ (v x) * (-1 / (b - a)))) x := by
    exact ((hθdiff (u x)).hasDerivAt.comp x (hu x)).mul
      ((hθdiff (v x)).hasDerivAt.comp x (hv x))
  refine ⟨f, (hθ.comp hu_smooth).mul (hθ.comp hv_smooth), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ θ (u x) * θ (v x) ∧ θ (u x) * θ (v x) ≤ 1
    constructor
    · exact mul_nonneg (hθmem (u x)).1 (hθmem (v x)).1
    · calc
        θ (u x) * θ (v x) ≤ (1 : ℝ) * 1 :=
          mul_le_mul (hθmem (u x)).2 (hθmem (v x)).2
            (hθmem (v x)).1 (by norm_num)
        _ = 1 := by norm_num
  · intro x
    change θ (u (-x)) * θ (v (-x)) = θ (u x) * θ (v x)
    have hux : u (-x) = v x := by
      dsimp [u, v]
      ring
    have hvx : v (-x) = u x := by
      dsimp [u, v]
      ring
    rw [hux, hvx, mul_comm]
  · intro x hx
    have hx' : -a ≤ x ∧ x ≤ a := abs_le.mp hx
    have hux : 1 ≤ u x := by
      change 1 ≤ (x + b) / (b - a)
      apply (le_div_iff₀ hgap).2
      linarith [hx'.1]
    have hvx : 1 ≤ v x := by
      change 1 ≤ (b - x) / (b - a)
      apply (le_div_iff₀ hgap).2
      linarith [hx'.2]
    change θ (u x) * θ (v x) = 1
    simp only [hθone (u x) hux, hθone (v x) hvx, mul_one]
  · intro x hx
    change θ (u x) * θ (v x) = 0
    rcases le_total x 0 with hsign | hsign
    · have hx' : b ≤ -x := by
        simpa only [abs_of_nonpos hsign] using hx
      have hux : u x ≤ 0 := by
        change (x + b) / (b - a) ≤ 0
        apply (div_le_iff₀ hgap).2
        linarith
      rw [hθzero (u x) hux, zero_mul]
    · have hx' : b ≤ x := by
        simpa only [abs_of_nonneg hsign] using hx
      have hvx : v x ≤ 0 := by
        change (b - x) / (b - a) ≤ 0
        apply (div_le_iff₀ hgap).2
        linarith
      rw [hθzero (v x) hvx, mul_zero]
  · intro x
    have hslope (t : ℝ) : |deriv θ t| ≤ 2 := by
      rw [abs_of_nonneg (hθderiv t).1]
      linarith [(hθderiv t).2]
    have hvalue (t : ℝ) : |θ t| ≤ 1 := by
      rw [abs_of_nonneg (hθmem t).1]
      exact (hθmem t).2
    have hneg : |(-1 : ℝ) / (b - a)| = 1 / (b - a) := by
      rw [neg_div, abs_neg, abs_of_nonneg hinv]
    have hdu : |deriv θ (u x) * (1 / (b - a))| ≤ 2 / (b - a) := by
      calc
        |deriv θ (u x) * (1 / (b - a))| =
            |deriv θ (u x)| * (1 / (b - a)) := by
              rw [abs_mul, abs_of_nonneg hinv]
        _ ≤ 2 * (1 / (b - a)) :=
          mul_le_mul_of_nonneg_right (hslope (u x)) hinv
        _ = 2 / (b - a) := by ring
    have hdv : |deriv θ (v x) * (-1 / (b - a))| ≤ 2 / (b - a) := by
      calc
        |deriv θ (v x) * (-1 / (b - a))| =
            |deriv θ (v x)| * (1 / (b - a)) := by
              rw [abs_mul, hneg]
        _ ≤ 2 * (1 / (b - a)) :=
          mul_le_mul_of_nonneg_right (hslope (v x)) hinv
        _ = 2 / (b - a) := by ring
    have hterm₁ :
        |(deriv θ (u x) * (1 / (b - a))) * θ (v x)| ≤ 2 / (b - a) := by
      calc
        |(deriv θ (u x) * (1 / (b - a))) * θ (v x)| =
            |deriv θ (u x) * (1 / (b - a))| * |θ (v x)| :=
          abs_mul _ _
        _ ≤ (2 / (b - a)) * 1 :=
          mul_le_mul hdu (hvalue (v x)) (abs_nonneg _) (by positivity)
        _ = 2 / (b - a) := mul_one _
    have hterm₂ :
        |θ (u x) * (deriv θ (v x) * (-1 / (b - a)))| ≤ 2 / (b - a) := by
      calc
        |θ (u x) * (deriv θ (v x) * (-1 / (b - a)))| =
            |θ (u x)| * |deriv θ (v x) * (-1 / (b - a))| :=
          abs_mul _ _
        _ ≤ 1 * (2 / (b - a)) :=
          mul_le_mul (hvalue (u x)) hdv (abs_nonneg _) (by norm_num)
        _ = 2 / (b - a) := one_mul _
    rw [(hdf x).deriv]
    calc
      _ ≤ |(deriv θ (u x) * (1 / (b - a))) * θ (v x)| +
          |θ (u x) * (deriv θ (v x) * (-1 / (b - a)))| :=
        abs_add_le _ _
      _ ≤ 2 / (b - a) + 2 / (b - a) := add_le_add hterm₁ hterm₂
      _ = 4 / (b - a) := by ring

/-- Central periodization preserves a derivative bound when the support is separated from the seams. -/
private theorem periodic_extension_deriv_bound {f : ℝ → ℝ} {L d C : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hsep : 4 * d ≤ L)
    (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ x, d ≤ |x| → f x = 0)
    (hderiv : ∀ x, |deriv f x| ≤ C) :
    ∀ x, |deriv (fun t : ℝ =>
      f (L * Int.fract ((t + L / 2) / L) - L / 2)) x| ≤ C := by
  intro x
  let n : ℤ := ⌊(x + L / 2) / L⌋
  let a : ℝ := (n : ℝ) * L - L / 2
  have hnx :
      (n : ℝ) ≤ (x + L / 2) / L ∧
        (x + L / 2) / L < (n : ℝ) + 1 :=
    Int.floor_eq_iff.mp (show ⌊(x + L / 2) / L⌋ = n from rfl)
  have hxlo : a ≤ x := by
    dsimp only [a]
    have hx' := (le_div_iff₀ hL).mp hnx.1
    linarith
  have hxhi : x < a + L := by
    dsimp only [a]
    have hx' := (div_lt_iff₀ hL).mp hnx.2
    nlinarith
  have hform (t : ℝ) (htlo : a ≤ t) (hthi : t < a + L) :
      L * Int.fract ((t + L / 2) / L) - L / 2 = t - (n : ℝ) * L := by
    have htfloor : ⌊(t + L / 2) / L⌋ = n := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hL).mpr
        dsimp only [a] at htlo
        linarith
      · apply (div_lt_iff₀ hL).mpr
        dsimp only [a] at hthi
        nlinarith
    rw [Int.fract, htfloor]
    field_simp [ne_of_gt hL] <;> ring
  by_cases hxa : a < x
  · have heq :
        (fun t : ℝ => f (L * Int.fract ((t + L / 2) / L) - L / 2))
          =ᶠ[𝓝 x] (fun t : ℝ => f (t - (n : ℝ) * L)) := by
      have hnhds : Ioo a (a + L) ∈ 𝓝 x :=
        isOpen_Ioo.mem_nhds ⟨hxa, hxhi⟩
      filter_upwards [hnhds] with t ht
      rw [hform t ht.1.le ht.2]
    have hdloc :
        HasDerivAt (fun t : ℝ => f (t - (n : ℝ) * L))
          (deriv f (x - (n : ℝ) * L)) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (((hf.differentiable (by simp)) (x - (n : ℝ) * L)).hasDerivAt.comp x
          ((hasDerivAt_id x).sub_const ((n : ℝ) * L)))
    have hg :
        HasDerivAt
          (fun t : ℝ => f (L * Int.fract ((t + L / 2) / L) - L / 2))
          (deriv f (x - (n : ℝ) * L)) x := by
      apply hdloc.congr_of_eventuallyEq
      first
      | exact heq
      | exact heq.symm
    rw [hg.deriv]
    exact hderiv (x - (n : ℝ) * L)
  · have hxa' : x = a := le_antisymm (le_of_not_gt hxa) hxlo
    have hnhds : Ioo (a - L / 4) (a + L / 4) ∈ 𝓝 x := by
      apply isOpen_Ioo.mem_nhds
      constructor <;> linarith
    have heq :
        (fun t : ℝ => f (L * Int.fract ((t + L / 2) / L) - L / 2))
          =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hnhds] with t ht
      change f (L * Int.fract ((t + L / 2) / L) - L / 2) = 0
      rcases ht with ⟨htlo, hthi⟩
      by_cases hat : a ≤ t
      · rw [hform t hat (by linarith)]
        apply hzero
        have hsign : t - (n : ℝ) * L ≤ 0 := by
          dsimp only [a] at hthi
          linarith
        rw [abs_of_nonpos hsign]
        dsimp only [a] at hthi
        linarith
      · have hta : t < a := lt_of_not_ge hat
        have htfloor : ⌊(t + L / 2) / L⌋ = n - 1 := by
          apply Int.floor_eq_iff.mpr
          constructor
          · rw [Int.cast_sub, Int.cast_one]
            apply (le_div_iff₀ hL).mpr
            dsimp only [a] at htlo
            nlinarith
          · rw [Int.cast_sub, Int.cast_one]
            apply (div_lt_iff₀ hL).mpr
            dsimp only [a] at hta
            nlinarith
        have hr :
            L * Int.fract ((t + L / 2) / L) - L / 2 =
              t - (n : ℝ) * L + L := by
          rw [Int.fract, htfloor]
          simp only [Int.cast_sub, Int.cast_one]
          field_simp [ne_of_gt hL] <;> ring
        rw [hr]
        apply hzero
        have hsign : 0 ≤ t - (n : ℝ) * L + L := by
          dsimp only [a] at htlo
          linarith
        rw [abs_of_nonneg hsign]
        dsimp only [a] at htlo
        linarith
    have hg :
        HasDerivAt
          (fun t : ℝ => f (L * Int.fract ((t + L / 2) / L) - L / 2))
          0 x := by
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      first
      | exact heq
      | exact heq.symm
    rw [hg.deriv, abs_zero]
    exact (abs_nonneg (deriv f 0)).trans (hderiv 0)

/-- The thickness of the ribbon: `d⁴ + d⁶` for `|q - q₀| ≤ d/2`, and `d⁶` for `|q - q₀| ≥ d`, either on the whole line or
periodically with the period `L`. -/
theorem exists_thickness {L : ℝ} (hL : 0 < L) (q₀ : ℝ) : ∃ C ≥ 1, ∀ d, 0 < d → d ≤ 1 → 4 * d ≤ L → ∀ per : Bool,
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ q, d ^ 6 ≤ h q ∧ h q ≤ d ^ 4 + d ^ 6) ∧ (∀ q, |deriv h q| ≤ C * d ^ 3) ∧
      (per = true → ∀ q, h (q + L) = h q) ∧ (∀ q, |q - q₀| ≤ d / 2 → h q = d ^ 4 + d ^ 6) ∧
      ∀ q, d ≤ |q - q₀| → (per = true → |q - q₀| ≤ L / 2) → h q = d ^ 6 := by
  obtain ⟨φ, hφsmooth, hφmem, hφeven, hφone, hφzero, hφderiv⟩ :=
    exists_even_step_cutoff (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)
  have hφbound (x : ℝ) : |deriv φ x| ≤ 8 := by
    have hx := hφderiv x
    norm_num at hx
    exact hx
  have hφdiff : Differentiable ℝ φ := hφsmooth.differentiable (by simp)
  refine ⟨8, by norm_num, ?_⟩
  intro d hd _hd_one hsep per
  let f : ℝ → ℝ := fun x => d ^ 4 * φ (x / d)
  have hscale : ContDiff ℝ ∞ (fun x : ℝ => x / d) := by
    fun_prop
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.mul (hφsmooth.comp hscale)
  have hfmem (x : ℝ) : 0 ≤ f x ∧ f x ≤ d ^ 4 := by
    change 0 ≤ d ^ 4 * φ (x / d) ∧ d ^ 4 * φ (x / d) ≤ d ^ 4
    constructor
    · exact mul_nonneg (pow_nonneg hd.le _) (hφmem (x / d)).1
    · calc
        d ^ 4 * φ (x / d) ≤ d ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left (hφmem (x / d)).2 (pow_nonneg hd.le _)
        _ = d ^ 4 := mul_one _
  have hfd (x : ℝ) :
      HasDerivAt f (d ^ 4 * (deriv φ (x / d) * (1 / d))) x := by
    exact (((hφdiff (x / d)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const d)).const_mul (d ^ 4))
  have hfderiv (x : ℝ) : |deriv f x| ≤ 8 * d ^ 3 := by
    rw [(hfd x).deriv, abs_mul, abs_of_nonneg (pow_nonneg hd.le 4),
      abs_mul, abs_of_pos (one_div_pos.mpr hd)]
    calc
      d ^ 4 * (|deriv φ (x / d)| * (1 / d)) ≤
          d ^ 4 * (8 * (1 / d)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hφbound (x / d))
            (le_of_lt (one_div_pos.mpr hd)))
          (pow_nonneg hd.le _)
      _ = 8 * d ^ 3 := by
        field_simp [ne_of_gt hd] <;> ring
  have hfzero (x : ℝ) (hx : d ≤ |x|) : f x = 0 := by
    have hx' : 1 ≤ |x / d| := by
      rw [abs_div, abs_of_pos hd]
      exact (le_div_iff₀ hd).2 (by simpa using hx)
    change d ^ 4 * φ (x / d) = 0
    rw [hφzero (x / d) hx', mul_zero]
  have hfone (x : ℝ) (hx : |x| ≤ d / 2) : f x = d ^ 4 := by
    have hx' : |x / d| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd]
      apply (div_le_iff₀ hd).2
      linarith
    change d ^ 4 * φ (x / d) = d ^ 4
    rw [hφone (x / d) hx', mul_one]
  obtain ⟨g, hgsmooth, hgmem, hgderiv, hgperiod, hgeq⟩ :
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
        (∀ x, 0 ≤ g x ∧ g x ≤ d ^ 4) ∧
        (∀ x, |deriv g x| ≤ 8 * d ^ 3) ∧
        (per = true → ∀ x, g (x + L) = g x) ∧
        ∀ x, (per = true → |x| ≤ L / 2) → g x = f x := by
    cases per with
    | false =>
      refine ⟨f, hf, hfmem, hfderiv, ?_, ?_⟩
      · intro h
        cases h
      · intro x _
        rfl
    | true =>
      let g : ℝ → ℝ := fun x =>
        f (L * Int.fract ((x + L / 2) / L) - L / 2)
      have hgsmooth : ContDiff ℝ ∞ g := by
        let F : ℝ × ℝ → ℝ := fun p => f (p.1 - L / 2)
        have hF : ContDiff ℝ ∞ F :=
          hf.comp (contDiff_fst.sub contDiff_const)
        have hFzero :
            ∀ t x : ℝ, t ≤ L / 2 - d ∨ L / 2 + d ≤ t → F (t, x) = 0 := by
          intro t x ht
          change f (t - L / 2) = 0
          apply hfzero
          rcases ht with ht | ht
          · rw [abs_of_nonpos (by linarith)]
            linarith
          · rw [abs_of_nonneg (by linarith)]
            linarith
        have hFp : ContDiff ℝ ∞
            (fun p : ℝ × ℝ => F (L * Int.fract (p.1 / L), p.2)) :=
          contDiff_fract (a := L / 2 - d) (b := L / 2 + d) (p := L)
            hF (by linarith) (by linarith) hL hFzero
        have hmap : ContDiff ℝ ∞ (fun x : ℝ => (x + L / 2, (0 : ℝ))) := by
          fun_prop
        exact hFp.comp hmap
      have hgperiod : ∀ x, g (x + L) = g x := by
        intro x
        have harg : (x + L + L / 2) / L = (x + L / 2) / L + 1 := by
          field_simp [ne_of_gt hL] <;> ring
        dsimp only [g]
        rw [harg, Int.fract_add_one]
      have hgeq : ∀ x, |x| ≤ L / 2 → g x = f x := by
        intro x hx
        obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
        by_cases hxlt : x < L / 2
        · have hfract : Int.fract ((x + L / 2) / L) = (x + L / 2) / L := by
            apply Int.fract_eq_self.mpr
            constructor
            · apply div_nonneg _ hL.le
              linarith
            · apply (div_lt_iff₀ hL).2
              linarith
          have hr : L * ((x + L / 2) / L) - L / 2 = x := by
            field_simp [ne_of_gt hL] <;> ring
          dsimp only [g]
          rw [hfract, hr]
        · have hxeq : x = L / 2 := le_antisymm hxhi (le_of_not_gt hxlt)
          subst x
          have harg : (L / 2 + L / 2) / L = 1 := by
            field_simp [ne_of_gt hL] <;> ring
          have hfract1 : Int.fract (1 : ℝ) = 0 := by
            simpa using (Int.fract_add_one (0 : ℝ))
          have hright : f (L / 2) = 0 := by
            apply hfzero
            rw [abs_of_pos (half_pos hL)]
            linarith
          have hleft : f (-(L / 2)) = 0 := by
            apply hfzero
            rw [abs_neg, abs_of_pos (half_pos hL)]
            linarith
          change f (L * Int.fract ((L / 2 + L / 2) / L) - L / 2) =
            f (L / 2)
          rw [harg, hfract1, mul_zero, zero_sub, hleft, hright]
      refine ⟨g, hgsmooth, ?_, ?_, ?_, ?_⟩
      · intro x
        exact hfmem (L * Int.fract ((x + L / 2) / L) - L / 2)
      · intro x
        exact periodic_extension_deriv_bound hL hd hsep hf hfzero hfderiv x
      · intro _ x
        exact hgperiod x
      · intro x hx
        exact hgeq x (hx rfl)
  have hshift : ContDiff ℝ ∞ (fun q : ℝ => q - q₀) := by
    fun_prop
  refine ⟨fun q => g (q - q₀) + d ^ 6,
    (hgsmooth.comp hshift).add contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hbounds := hgmem (q - q₀)
    change d ^ 6 ≤ g (q - q₀) + d ^ 6 ∧
      g (q - q₀) + d ^ 6 ≤ d ^ 4 + d ^ 6
    constructor <;> linarith [hbounds.1, hbounds.2]
  · intro q
    have hqderiv :
        HasDerivAt (fun t : ℝ => g (t - q₀) + d ^ 6)
          (deriv g (q - q₀)) q := by
      simpa using
        ((((hgsmooth.differentiable (by simp)) (q - q₀)).hasDerivAt.comp q
          ((hasDerivAt_id q).sub_const q₀)).add_const (d ^ 6))
    rw [hqderiv.deriv]
    exact hgderiv (q - q₀)
  · intro hper q
    change g (q + L - q₀) + d ^ 6 = g (q - q₀) + d ^ 6
    rw [show q + L - q₀ = (q - q₀) + L by ring, hgperiod hper (q - q₀)]
  · intro q hq
    change g (q - q₀) + d ^ 6 = d ^ 4 + d ^ 6
    rw [hgeq (q - q₀) (by intro _; linarith), hfone (q - q₀) hq]
  · intro q hq hqper
    change g (q - q₀) + d ^ 6 = d ^ 6
    rw [hgeq (q - q₀) hqper, hfzero (q - q₀) hq, zero_add]

/-- The cutoff functions. The outer one does not depend on `η`. -/
theorem exists_cutoff {y₀ y₁ : ℝ} (h₀ : 0 < y₀) (h₁ : y₀ < y₁) : ∃ χ : ℝ → ℝ, (∃ C, ∀ y, |deriv χ y| ≤ C) ∧
    ∀ η, 0 < η → η < 1 → ∃ κ : ℝ → ℝ, IsCutoff κ χ y₀ y₁ ∧ ∀ s, |s| ≤ 1 - η → κ s = 1 := by
  obtain ⟨χ, hχsmooth, hχmem, hχeven, hχone, hχzero, hχderiv⟩ :=
    exists_even_step_cutoff h₁
  refine ⟨χ, ⟨4 / (y₁ - y₀), hχderiv⟩, ?_⟩
  intro η hη hηone
  have hinner : 1 - η < (1 : ℝ) := by linarith
  obtain ⟨κ, hκsmooth, hκmem, hκeven, hκone, hκzero, hκderiv⟩ :=
    exists_even_step_cutoff hinner
  refine ⟨κ, ?_, hκone⟩
  exact
    { contDiff_core := hκsmooth
      core_mem := hκmem
      core_even := hκeven
      core_zero := hκzero
      contDiff_outer := hχsmooth
      outer_mem := hχmem
      outer_even := hχeven
      outer_one := hχone
      outer_zero := hχzero
      pos := h₀
      lt := h₁ }

end PlasmaEnergy
