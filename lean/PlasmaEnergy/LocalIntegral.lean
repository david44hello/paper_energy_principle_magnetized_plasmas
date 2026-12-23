-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEnergy.Local

public section

/-!
# The integral over a cell in coordinates along and across the field
-/

open scoped ContDiff
open MeasureTheory Set

namespace PlasmaEnergy

private theorem det_add_horizontal (s t : ℝ) (a : Space) :
    (fderiv ℝ (fun b : Space => b + !₂[s, t, 0]) a).det = 1 := by
  have hd :
      fderiv ℝ (fun b : Space => b + !₂[s, t, 0]) a =
        ContinuousLinearMap.id ℝ Space :=
    ((hasFDerivAt_id a).add_const (!₂[s, t, 0] : Space)).fderiv
  rw [hd]
  change (LinearMap.id : Space →ₗ[ℝ] Space).det = 1
  exact LinearMap.det_id

/-- A horizontal translation preserves a layer with no held points. -/
private theorem add_horizontal_isPlasmaMap (L₀ L₁ H s t : ℝ) :
    (layer L₀ L₁ H ∅).IsPlasmaMap (fun a : Space => a + !₂[s, t, 0]) := by
  refine
    { smooth := ?_
      bijOn := ?_
      det_pos := ?_
      periodic := ?_
      held := ?_ }
  · exact
      ((contDiff_id : ContDiff ℝ ∞ (fun a : Space => a)).add
        (contDiff_const :
          ContDiff ℝ ∞ (fun _ : Space => (!₂[s, t, 0] : Space)))).smoothUpTo _
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      apply mem_layer_carrier.mpr
      change 0 ≤ a 2 + 0 ∧ a 2 + 0 ≤ H
      simpa only [add_zero] using (mem_layer_carrier.mp ha)
    · intro a ha b hb hab
      exact add_right_cancel hab
    · intro b hb
      refine ⟨b - !₂[s, t, 0], ?_, sub_add_cancel b _⟩
      apply mem_layer_carrier.mpr
      change 0 ≤ b 2 - 0 ∧ b 2 - 0 ≤ H
      simpa only [sub_zero] using (mem_layer_carrier.mp hb)
  · intro a ha
    rw [det_add_horizontal]
    exact zero_lt_one
  · intro a ha p hp
    change (a + p) + !₂[s, t, 0] = (a + !₂[s, t, 0]) + p
    abel
  · intro a ha
    exact False.elim ha

/-- The integral of a periodic function over a layer cell is invariant under every horizontal translation. -/
private theorem integral_cell_add_horizontal (vert : Bool) {L₀ L₁ H : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (s t : ℝ)
    {f : Space → ℝ}
    (hper : ∀ a ∈ (straightLayer vert L₀ L₁ H).carrier,
      ∀ p ∈ (straightLayer vert L₀ L₁ H).periods, f (a + p) = f a) :
    ∫ a in (straightLayer vert L₀ L₁ H).cell, f (a + !₂[s, t, 0]) =
      ∫ a in (straightLayer vert L₀ L₁ H).cell, f a := by
  have hG : (layer L₀ L₁ H ∅).IsRegular :=
    layer_isRegular h₀ h₁ hH isClosed_empty (empty_subset _) (by
      intro a ha m n
      exact False.elim ha)
  have hchange :=
    integral_comp_mul_det hG (add_horizontal_isPlasmaMap L₀ L₁ H s t) (f := f) (by
      intro a ha p hp
      exact hper a ha p hp)
  simpa only [straightLayer, layer, det_add_horizontal, mul_one] using hchange

/-- The half-open cell and the closed coordinate box differ by a null set. -/
private theorem integral_cell_pi_box (vert : Bool) (L₀ L₁ H : ℝ) (g : Space → ℝ) :
    ∫ a in (straightLayer vert L₀ L₁ H).cell, g a =
      ∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], g (WithLp.toLp 2 x) := by
  change
    ∫ a in (layer L₀ L₁ H (if vert then plates H else ∅)).cell, g a =
      ∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], g (WithLp.toLp 2 x)
  have he : MeasurableEmbedding (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb he]
  refine setIntegral_congr_set ?_
  have hcell :
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) ⁻¹'
          (layer L₀ L₁ H (if vert then plates H else ∅)).cell =
        univ.pi ![Ico 0 L₀, Ico 0 L₁, Icc 0 H] := by
    ext x
    simp [mem_layer_cell, Fin.forall_fin_succ, mem_pi]
  have hbox :
      Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H] =
        univ.pi ![Icc 0 L₀, Icc 0 L₁, Icc 0 H] := by
    ext x
    simp only [← pi_univ_Icc, mem_pi, Fin.forall_fin_succ]
    simp
  rw [hcell, hbox, volume_pi]
  refine Measure.ae_eq_set_pi fun i _ => ?_
  fin_cases i
  · exact Ico_ae_eq_Icc
  · exact Ico_ae_eq_Icc
  · exact Filter.EventuallyEq.rfl

/-- An oriented integral with increasing endpoints is the integral over the closed interval. -/
private theorem intervalIntegral_eq_setIntegral_Icc (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_set
    ((show Ico a b =ᵐ[volume] Ioc a b from Ico_ae_eq_Ioc).symm.trans
      (show Ico a b =ᵐ[volume] Icc a b from Ico_ae_eq_Icc))

/-- Translation carries a closed interval to the interval with translated endpoints. -/
private theorem integral_Icc_comp_add_right (f : ℝ → ℝ) (a b d : ℝ)
    (hab : a ≤ b) :
    (∫ x in Icc a b, f (x + d)) = ∫ x in Icc (a + d) (b + d), f x := by
  calc
    _ = ∫ x in a..b, f (x + d) :=
      (intervalIntegral_eq_setIntegral_Icc (fun x => f (x + d)) hab).symm
    _ = ∫ x in a + d..b + d, f x :=
      intervalIntegral.integral_comp_add_right f d
    _ = _ :=
      intervalIntegral_eq_setIntegral_Icc f (by linarith)

/-- The integral over a two-dimensional coordinate box can be taken in either order. -/
private theorem integral_finTwo_box_fubini (rev : Bool) (A B : ℝ)
    {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc (0 : Fin 2 → ℝ) ![A, B])) :
    ∫ x in Icc (0 : Fin 2 → ℝ) ![A, B], g x =
      if rev then
        ∫ y in Icc 0 B, ∫ l in Icc 0 A, g ![l, y]
      else
        ∫ y in Icc 0 A, ∫ l in Icc 0 B, g ![y, l] := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let T : ℝ × ℝ → (Fin 2 → ℝ) := fun p => ![p.1, p.2]
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hc : Continuous T := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hm :
      MapsTo T (Icc 0 A ×ˢ Icc 0 B) (Icc (0 : Fin 2 → ℝ) ![A, B]) := by
    intro p hp
    constructor
    · intro i
      fin_cases i
      · exact hp.1.1
      · exact hp.2.1
    · intro i
      fin_cases i
      · exact hp.1.2
      · exact hp.2.2
  have hF :
      IntegrableOn (fun p : ℝ × ℝ => g (T p))
        (Icc 0 A ×ˢ Icc 0 B) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
      (hg.comp hc.continuousOn hm)
  have hpre :
      e ⁻¹' (Icc 0 A ×ˢ Icc 0 B) =
        Icc (0 : Fin 2 → ℝ) ![A, B] := by
    ext x
    change
      ((0 ≤ x 0 ∧ x 0 ≤ A) ∧ (0 ≤ x 1 ∧ x 1 ≤ B)) ↔
        ((∀ i : Fin 2, 0 ≤ x i) ∧
          (∀ i : Fin 2, x i ≤ (![A, B] : Fin 2 → ℝ) i))
    simp [Fin.forall_fin_succ, and_assoc, and_left_comm, and_comm]
  have hT (x : Fin 2 → ℝ) : T (e x) = x := by
    ext i
    fin_cases i <;> rfl
  have hprod :
      ∫ x in Icc (0 : Fin 2 → ℝ) ![A, B], g x =
        ∫ p in Icc 0 A ×ˢ Icc 0 B, g (T p) := by
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
    simp only [hT]
  have hiter :
      (∫ p in Icc 0 A ×ˢ Icc 0 B, g (T p)) =
        ∫ y in Icc 0 A, ∫ l in Icc 0 B, g (T (y, l)) := by
    first
    | exact setIntegral_prod _ hF
    | simpa using (setIntegral_prod _ hF)
    | simpa only [Measure.prod_volume] using (setIntegral_prod _ hF)
    | simpa only [Measure.volume_eq_prod] using (setIntegral_prod _ hF)
  rw [hprod, hiter]
  cases rev with
  | false => rfl
  | true =>
    have hFi :
        Integrable (fun p : ℝ × ℝ => g (T p))
          ((volume.restrict (Icc 0 A)).prod (volume.restrict (Icc 0 B))) := by
      simpa only [IntegrableOn, ← Measure.prod_restrict] using hF
    exact integral_integral_swap hFi

/-- Fubini's theorem on a rectangular box, with the coordinate along the field integrated last. -/
private theorem integral_pi_box_fubini (vert : Bool) {L₀ L₁ H : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H)
    {g : (Fin 3 → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H])) :
    ∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], g x =
      ∫ q in (if vert then Icc 0 L₀ else Icc 0 H),
        ∫ y in Icc 0 L₁,
          ∫ l in (if vert then Icc 0 H else Icc 0 L₀),
            g (if vert then ![q, y, l] else ![l, y, q]) := by
  let i : Fin 3 := if vert then 0 else 2
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let J : Set ℝ := if vert then Icc 0 L₀ else Icc 0 H
  let K : Set (Fin 2 → ℝ) :=
    if vert then Icc 0 ![L₁, H] else Icc 0 ![L₀, L₁]
  let T : ℝ × (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun p =>
    if vert then ![p.1, p.2 0, p.2 1] else ![p.2 0, p.2 1, p.1]
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hT (x : Fin 3 → ℝ) : T (e x) = x := by
    cases vert <;> ext j <;> fin_cases j <;> rfl
  have hpre :
      e ⁻¹' (J ×ˢ K) = Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H] := by
    ext x
    cases vert with
    | false =>
      change
        ((0 ≤ x 2 ∧ x 2 ≤ H) ∧
          ((∀ j : Fin 2, 0 ≤ x ((2 : Fin 3).succAbove j)) ∧
            (∀ j : Fin 2,
              x ((2 : Fin 3).succAbove j) ≤ (![L₀, L₁] : Fin 2 → ℝ) j))) ↔
          ((∀ j : Fin 3, 0 ≤ x j) ∧
            (∀ j : Fin 3, x j ≤ (![L₀, L₁, H] : Fin 3 → ℝ) j))
      constructor
      · rintro ⟨hx, hl, hu⟩
        constructor
        · intro j
          fin_cases j
          · exact hl 0
          · exact hl 1
          · exact hx.1
        · intro j
          fin_cases j
          · exact hu 0
          · exact hu 1
          · exact hx.2
      · rintro ⟨hl, hu⟩
        refine ⟨⟨hl 2, hu 2⟩, ?_, ?_⟩
        · intro j
          fin_cases j
          · exact hl 0
          · exact hl 1
        · intro j
          fin_cases j
          · exact hu 0
          · exact hu 1
    | true =>
      change
        ((0 ≤ x 0 ∧ x 0 ≤ L₀) ∧
          ((∀ j : Fin 2, 0 ≤ x ((0 : Fin 3).succAbove j)) ∧
            (∀ j : Fin 2,
              x ((0 : Fin 3).succAbove j) ≤ (![L₁, H] : Fin 2 → ℝ) j))) ↔
          ((∀ j : Fin 3, 0 ≤ x j) ∧
            (∀ j : Fin 3, x j ≤ (![L₀, L₁, H] : Fin 3 → ℝ) j))
      constructor
      · rintro ⟨hx, hl, hu⟩
        constructor
        · intro j
          fin_cases j
          · exact hx.1
          · exact hl 0
          · exact hl 1
        · intro j
          fin_cases j
          · exact hx.2
          · exact hu 0
          · exact hu 1
      · rintro ⟨hl, hu⟩
        refine ⟨⟨hl 0, hu 0⟩, ?_, ?_⟩
        · intro j
          fin_cases j
          · exact hl 1
          · exact hl 2
        · intro j
          fin_cases j
          · exact hu 1
          · exact hu 2
  have hc : Continuous T := by
    cases vert <;> apply continuous_pi <;> intro j <;> fin_cases j <;>
      dsimp [T] <;> fun_prop
  have hm :
      MapsTo T (J ×ˢ K) (Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H]) := by
    intro p hp
    cases vert with
    | false =>
      change
        p.1 ∈ Icc 0 H ∧ p.2 ∈ Icc (0 : Fin 2 → ℝ) ![L₀, L₁] at hp
      constructor
      · intro j
        fin_cases j
        · exact hp.2.1 0
        · exact hp.2.1 1
        · exact hp.1.1
      · intro j
        fin_cases j
        · exact hp.2.2 0
        · exact hp.2.2 1
        · exact hp.1.2
    | true =>
      change
        p.1 ∈ Icc 0 L₀ ∧ p.2 ∈ Icc (0 : Fin 2 → ℝ) ![L₁, H] at hp
      constructor
      · intro j
        fin_cases j
        · exact hp.1.1
        · exact hp.2.1 0
        · exact hp.2.1 1
      · intro j
        fin_cases j
        · exact hp.1.2
        · exact hp.2.2 0
        · exact hp.2.2 1
  have hF :
      ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => g (T p)) (J ×ˢ K) :=
    hg.comp hc.continuousOn hm
  have hcompact : IsCompact (J ×ˢ K) := by
    cases vert <;> exact isCompact_Icc.prod isCompact_Icc
  have hInt :
      IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => g (T p))
        (J ×ˢ K) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact hcompact hF
  calc
    _ = ∫ p in J ×ˢ K, g (T p) := by
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
      simp only [hT]
    _ = ∫ q in J, ∫ z in K, g (T (q, z)) := by
      first
      | exact setIntegral_prod _ hInt
      | simpa using (setIntegral_prod _ hInt)
      | simpa only [Measure.prod_volume] using (setIntegral_prod _ hInt)
      | simpa only [Measure.volume_eq_prod] using (setIntegral_prod _ hInt)
    _ = _ := by
      cases vert with
      | false =>
        apply setIntegral_congr_fun measurableSet_Icc
        intro q hq
        have hslice :
            ContinuousOn (fun z : Fin 2 → ℝ => g (T (q, z))) K :=
          hF.comp
            ((continuous_const.prodMk continuous_id :
              Continuous (fun z : Fin 2 → ℝ => (q, z))).continuousOn)
            (fun z hz => ⟨hq, hz⟩)
        exact integral_finTwo_box_fubini true L₀ L₁ hslice
      | true =>
        apply setIntegral_congr_fun measurableSet_Icc
        intro q hq
        have hslice :
            ContinuousOn (fun z : Fin 2 → ℝ => g (T (q, z))) K :=
          hF.comp
            ((continuous_const.prodMk continuous_id :
              Continuous (fun z : Fin 2 → ℝ => (q, z))).continuousOn)
            (fun z hz => ⟨hq, hz⟩)
        exact integral_finTwo_box_fubini false L₁ H hslice

/-- Fubini's theorem on a real rectangular box, with centred transverse coordinates. -/
private theorem integral_pi_box_translate_coordinates (vert : Bool) {L₀ L₁ H : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (q₀ : ℝ)
    {g : (Fin 3 → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H])) :
    ∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], g x =
      ∫ q in (if vert then Icc (q₀ - L₀ / 2) (q₀ + L₀ / 2) else Icc 0 H),
        ∫ y in Icc (-(L₁ / 2)) (L₁ / 2),
          ∫ l in (if vert then Icc 0 H else Icc 0 L₀),
            g (if vert then ![q - (q₀ - L₀ / 2), y + L₁ / 2, l]
              else ![l, y + L₁ / 2, q]) := by
  have hy (F : ℝ → ℝ) :
      (∫ y in Icc (-(L₁ / 2)) (L₁ / 2), F (y + L₁ / 2)) =
        ∫ y in Icc 0 L₁, F y := by
    have ha : -(L₁ / 2) + L₁ / 2 = 0 := by ring
    have hb : L₁ / 2 + L₁ / 2 = L₁ := by ring
    simpa only [ha, hb] using
      (integral_Icc_comp_add_right F (-(L₁ / 2)) (L₁ / 2) (L₁ / 2)
        (by linarith))
  cases vert with
  | false =>
    change
      (∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], g x) =
        ∫ q in Icc 0 H,
          ∫ y in Icc (-(L₁ / 2)) (L₁ / 2),
            ∫ l in Icc 0 L₀, g ![l, y + L₁ / 2, q]
    calc
      _ = ∫ q in Icc 0 H, ∫ y in Icc 0 L₁,
            ∫ l in Icc 0 L₀, g ![l, y, q] :=
        integral_pi_box_fubini false h₀ h₁ hH hg
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro q hq
        exact (hy (fun y => ∫ l in Icc 0 L₀, g ![l, y, q])).symm
  | true =>
    change
      (∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H], g x) =
        ∫ q in Icc (q₀ - L₀ / 2) (q₀ + L₀ / 2),
          ∫ y in Icc (-(L₁ / 2)) (L₁ / 2),
            ∫ l in Icc 0 H, g ![q - (q₀ - L₀ / 2), y + L₁ / 2, l]
    calc
      _ = ∫ q in Icc 0 L₀, ∫ y in Icc 0 L₁,
            ∫ l in Icc 0 H, g ![q, y, l] :=
        integral_pi_box_fubini true h₀ h₁ hH hg
      _ = ∫ q in Icc (q₀ - L₀ / 2) (q₀ + L₀ / 2),
            ∫ y in Icc 0 L₁,
              ∫ l in Icc 0 H, g ![q - (q₀ - L₀ / 2), y, l] := by
        have hshift :=
          integral_Icc_comp_add_right
            (fun q : ℝ => ∫ y in Icc 0 L₁, ∫ l in Icc 0 H, g ![q, y, l])
            (q₀ - L₀ / 2) (q₀ + L₀ / 2) (-(q₀ - L₀ / 2))
            (by linarith)
        have ha : (q₀ - L₀ / 2) + -(q₀ - L₀ / 2) = 0 := by ring
        have hb : (q₀ + L₀ / 2) + -(q₀ - L₀ / 2) = L₀ := by ring
        rw [ha, hb] at hshift
        simpa only [sub_eq_add_neg] using hshift.symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro q hq
        exact
          (hy (fun y =>
            ∫ l in Icc 0 H, g ![q - (q₀ - L₀ / 2), y, l])).symm

/-- Translation of a rectangular cell followed by the coordinate permutation and Fubini's theorem. -/
private theorem integral_cell_translate_coordinates (vert : Bool) {L₀ L₁ H : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (q₀ y₀ : ℝ)
    {f : Space → ℝ} (hf : ContinuousOn f (straightLayer vert L₀ L₁ H).carrier) :
    ∫ a in (straightLayer vert L₀ L₁ H).cell,
        f (a + !₂[if vert then q₀ - L₀ / 2 else 0, y₀ - L₁ / 2, 0]) =
      ∫ q in (if vert then Icc (q₀ - L₀ / 2) (q₀ + L₀ / 2) else Icc 0 H),
        ∫ y in Icc (-(L₁ / 2)) (L₁ / 2),
          ∫ l in (if vert then Icc 0 H else Icc 0 L₀),
            f (place vert y₀ ((q, l), y)) := by
  have hc : Continuous (fun x : Fin 3 → ℝ =>
      (WithLp.toLp 2 x : Space) +
        !₂[if vert then q₀ - L₀ / 2 else 0, y₀ - L₁ / 2, 0]) :=
    (PiLp.continuous_toLp 2 _).add continuous_const
  have hg : ContinuousOn
      (fun x : Fin 3 → ℝ =>
        f ((WithLp.toLp 2 x : Space) +
          !₂[if vert then q₀ - L₀ / 2 else 0, y₀ - L₁ / 2, 0]))
      (Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H]) := by
    apply hf.comp hc.continuousOn
    intro x hx
    apply mem_layer_carrier.mpr
    change 0 ≤ x 2 + 0 ∧ x 2 + 0 ≤ H
    simpa only [add_zero] using
      (show 0 ≤ x 2 ∧ x 2 ≤ H from ⟨hx.1 2, hx.2 2⟩)
  have hpoint (q y l : ℝ) :
      (WithLp.toLp 2
          (if vert then ![q - (q₀ - L₀ / 2), y + L₁ / 2, l]
            else ![l, y + L₁ / 2, q]) : Space) +
          !₂[if vert then q₀ - L₀ / 2 else 0, y₀ - L₁ / 2, 0] =
        place vert y₀ ((q, l), y) := by
    cases vert with
    | false =>
      ext i
      fin_cases i
      · change l + 0 = l
        ring
      · change (y + L₁ / 2) + (y₀ - L₁ / 2) = y₀ + y
        ring
      · change q + 0 = q
        ring
    | true =>
      ext i
      fin_cases i
      · change (q - (q₀ - L₀ / 2)) + (q₀ - L₀ / 2) = q
        ring
      · change (y + L₁ / 2) + (y₀ - L₁ / 2) = y₀ + y
        ring
      · change l + 0 = l
        ring
  calc
    _ = ∫ x in Icc (0 : Fin 3 → ℝ) ![L₀, L₁, H],
          f ((WithLp.toLp 2 x : Space) +
            !₂[if vert then q₀ - L₀ / 2 else 0, y₀ - L₁ / 2, 0]) :=
      integral_cell_pi_box vert L₀ L₁ H _
    _ = _ := by
      simpa only [hpoint] using
        (integral_pi_box_translate_coordinates vert h₀ h₁ hH q₀ hg)

/-- The integral of a periodic function over a cell, in the coordinates. The range of `y` is centred at `y₀`, and the
range of the periodic coordinate of the plane is centred at `q₀` for a vertical field. -/
theorem integral_cell_eq (vert : Bool) {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (q₀ y₀ : ℝ)
    {f : Space → ℝ} (hf : ContinuousOn f (straightLayer vert L₀ L₁ H).carrier)
    (hper : ∀ a ∈ (straightLayer vert L₀ L₁ H).carrier, ∀ p ∈ (straightLayer vert L₀ L₁ H).periods, f (a + p) = f a) :
    ∫ a in (straightLayer vert L₀ L₁ H).cell, f a =
      ∫ q in (if vert then Icc (q₀ - L₀ / 2) (q₀ + L₀ / 2) else Icc 0 H), ∫ y in Icc (-(L₁ / 2)) (L₁ / 2),
        ∫ l in (if vert then Icc 0 H else Icc 0 L₀), f (place vert y₀ ((q, l), y)) := by
  calc
    _ = ∫ a in (straightLayer vert L₀ L₁ H).cell,
          f (a + !₂[if vert then q₀ - L₀ / 2 else 0, y₀ - L₁ / 2, 0]) :=
      (integral_cell_add_horizontal vert h₀ h₁ hH
        (if vert then q₀ - L₀ / 2 else 0) (y₀ - L₁ / 2) hper).symm
    _ = _ := integral_cell_translate_coordinates vert h₀ h₁ hH q₀ y₀ hf

end PlasmaEnergy
