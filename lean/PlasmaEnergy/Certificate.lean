-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

public section

/-!
# The two polynomial inequalities of Proposition 10

A polynomial in `y` and `Y` with integer coefficients is a list of rows; row `i` is the list of the coefficients of
`y ^ i * Y ^ j`. The kernel multiplies the polynomials out and passes to the Bernstein form on the unit square,
whose coefficients are all non-negative. No floating-point numbers are used.
-/

namespace PlasmaEnergy.Certificate

/-! ## Polynomials in one variable -/

/-- The value of a polynomial in one variable. -/
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * ev l x

/-- The sum of two polynomials. -/
def add : List ℤ → List ℤ → List ℤ
  | [], l => l
  | c :: k, [] => c :: k
  | c :: k, d :: l => (c + d) :: add k l

/-- The product with a number. -/
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map fun d => c * d

/-- The product of two polynomials. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: k, l => add (smul c l) (0 :: mul k l)

theorem ev_add (k l : List ℤ) (x : ℝ) : ev (add k l) x = ev k x + ev l x := by
  induction k generalizing l with
  | nil => simp [add, ev]
  | cons c k ih =>
    cases l with
    | nil => simp [add, ev]
    | cons d l => simp only [add, ev, ih]; push_cast; ring

theorem ev_smul (c : ℤ) (l : List ℤ) (x : ℝ) : ev (smul c l) x = c * ev l x := by
  induction l with
  | nil => simp [smul, ev]
  | cons d l ih =>
    have : smul c (d :: l) = (c * d) :: smul c l := rfl
    rw [this, ev, ev, ih]; push_cast; ring

theorem ev_mul (k l : List ℤ) (x : ℝ) : ev (mul k l) x = ev k x * ev l x := by
  induction k with
  | nil => simp [mul, ev]
  | cons c k ih => simp only [mul, ev, ev_add, ev_smul, ih]; push_cast; ring

/-- The value of the homogeneous polynomial `∑ c_k x^k u^(n-k)`, where `n + 1` is the length of the list. -/
def evh : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: l, x, u => c * u ^ l.length + x * evh l x u

/-- The row `n` of Pascal's triangle. -/
def row : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => add (row n ++ [0]) (0 :: row n)

/-- The coefficients of `∑ c_i x^i (x + u)^(n-i)` as a homogeneous polynomial. Up to positive factors these are
the Bernstein coefficients. -/
def hom : List ℤ → List ℤ
  | [] => []
  | c :: l => add (smul c (row l.length)) (0 :: hom l)

theorem length_add (k l : List ℤ) (h : k.length = l.length) : (add k l).length = l.length := by
  induction k generalizing l with
  | nil => simp [add]
  | cons c k ih =>
    cases l with
    | nil => simp at h
    | cons d l => simp only [List.length_cons, add_left_inj] at h; simp [add, ih l h]

theorem length_smul (c : ℤ) (l : List ℤ) : (smul c l).length = l.length := by simp [smul]

theorem length_row (n : ℕ) : (row n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, length_add _ _ (by simp)]; simp [ih]

theorem length_hom (l : List ℤ) : (hom l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [hom, length_add _ _ (by simp [length_smul, length_row, ih])]; simp [ih]

theorem evh_add (k l : List ℤ) (h : k.length = l.length) (x u : ℝ) :
    evh (add k l) x u = evh k x u + evh l x u := by
  induction k generalizing l with
  | nil =>
    cases l with
    | nil => simp [add, evh]
    | cons d l => simp at h
  | cons c k ih =>
    cases l with
    | nil => simp at h
    | cons d l =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [add, evh, ih l h, length_add k l h, h]; push_cast; ring

theorem evh_smul (c : ℤ) (l : List ℤ) (x u : ℝ) : evh (smul c l) x u = c * evh l x u := by
  induction l with
  | nil => simp [smul, evh]
  | cons d l ih =>
    have : smul c (d :: l) = (c * d) :: smul c l := rfl
    rw [this, evh, evh, ih, length_smul]; push_cast; ring

theorem evh_append_zero (l : List ℤ) (x u : ℝ) : evh (l ++ [0]) x u = u * evh l x u := by
  induction l with
  | nil => simp [evh]
  | cons c l ih => simp only [List.cons_append, evh, ih, List.length_append, List.length_singleton]; ring

theorem evh_row (n : ℕ) (x u : ℝ) : evh (row n) x u = (x + u) ^ n := by
  induction n with
  | zero => simp [row, evh]
  | succ n ih => rw [row, evh_add _ _ (by simp), evh_append_zero, evh, ih]; push_cast; ring

theorem evh_hom (l : List ℤ) (x u : ℝ) (h : x + u = 1) : evh (hom l) x u = ev l x := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [hom, evh_add _ _ (by simp [length_smul, length_row, length_hom]), evh_smul, evh_row, evh, ih, h, ev]
    push_cast; ring

theorem evh_nonneg (l : List ℤ) (hl : ∀ c ∈ l, 0 ≤ c) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    0 ≤ evh l x u := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast hl c (by simp)
    have h2 := ih fun d hd => hl d (by simp [hd])
    rw [evh]; positivity

theorem ev_nonneg (l : List ℤ) (hl : ∀ c ∈ hom l, 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ ev l x := by
  rw [← evh_hom l x (1 - x) (by ring)]
  exact evh_nonneg _ hl hx (by linarith)

/-! ## Polynomials in two variables -/

/-- The value of a polynomial in two variables. -/
def ev2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | l :: L, y, Y => ev l Y + y * ev2 L y Y

/-- The sum of two polynomials. -/
def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], L => L
  | k :: K, [] => k :: K
  | k :: K, l :: L => add k l :: add2 K L

/-- The product with a polynomial in the second variable. -/
def smul2 (k : List ℤ) (L : List (List ℤ)) : List (List ℤ) := L.map fun l => mul k l

/-- The product of two polynomials. -/
def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | k :: K, L => add2 (smul2 k L) ([] :: mul2 K L)

theorem ev2_add (K L : List (List ℤ)) (y Y : ℝ) : ev2 (add2 K L) y Y = ev2 K y Y + ev2 L y Y := by
  induction K generalizing L with
  | nil => simp [add2, ev2]
  | cons k K ih =>
    cases L with
    | nil => simp [add2, ev2]
    | cons l L => simp only [add2, ev2, ih, ev_add]; ring

theorem ev2_smul (k : List ℤ) (L : List (List ℤ)) (y Y : ℝ) : ev2 (smul2 k L) y Y = ev k Y * ev2 L y Y := by
  induction L with
  | nil => simp [smul2, ev2]
  | cons l L ih =>
    have : smul2 k (l :: L) = mul k l :: smul2 k L := rfl
    rw [this, ev2, ev2, ih, ev_mul]; ring

theorem ev2_mul (K L : List (List ℤ)) (y Y : ℝ) : ev2 (mul2 K L) y Y = ev2 K y Y * ev2 L y Y := by
  induction K with
  | nil => simp [mul2, ev2]
  | cons k K ih => simp only [mul2, ev2, ev2_add, ev2_smul, ih, ev]; ring

/-- The value of a polynomial that is homogeneous in the first variable. -/
def evh2 : List (List ℤ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | l :: L, y, u, Y => ev l Y * u ^ L.length + y * evh2 L y u Y

/-- The Bernstein form in the first variable, up to positive factors. -/
def hom2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | l :: L => add2 ((row L.length).map fun c => smul c l) ([] :: hom2 L)

theorem length_add2 (K L : List (List ℤ)) (h : K.length = L.length) : (add2 K L).length = L.length := by
  induction K generalizing L with
  | nil => simp [add2]
  | cons c k ih =>
    cases L with
    | nil => simp at h
    | cons d l => simp only [List.length_cons, add_left_inj] at h; simp [add2, ih l h]

theorem length_hom2 (L : List (List ℤ)) : (hom2 L).length = L.length := by
  induction L with
  | nil => rfl
  | cons c l ih => rw [hom2, length_add2 _ _ (by simp [length_row, ih])]; simp [ih]

theorem evh2_add (K L : List (List ℤ)) (h : K.length = L.length) (y u Y : ℝ) :
    evh2 (add2 K L) y u Y = evh2 K y u Y + evh2 L y u Y := by
  induction K generalizing L with
  | nil =>
    cases L with
    | nil => simp [add2, evh2]
    | cons d l => simp at h
  | cons c k ih =>
    cases L with
    | nil => simp at h
    | cons d l =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [add2, evh2, ih l h, length_add2 k l h, h, ev_add]; ring

theorem evh2_map_smul (r l : List ℤ) (y u Y : ℝ) :
    evh2 (r.map fun c => smul c l) y u Y = evh r y u * ev l Y := by
  induction r with
  | nil => simp [evh2, evh]
  | cons c r ih => simp only [List.map_cons, evh2, evh, ih, ev_smul, List.length_map]; ring

theorem evh2_hom2 (L : List (List ℤ)) (y u Y : ℝ) (h : y + u = 1) : evh2 (hom2 L) y u Y = ev2 L y Y := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [hom2, evh2_add _ _ (by simp [length_row, length_hom2]), evh2_map_smul, evh_row, evh2, ih, h, ev2, ev]
    ring

theorem evh2_nonneg (L : List (List ℤ)) {y u Y : ℝ} (hL : ∀ l ∈ L, 0 ≤ ev l Y) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    0 ≤ evh2 L y u Y := by
  induction L with
  | nil => exact le_rfl
  | cons l L ih =>
    have h1 := hL l (by simp)
    have h2 := ih fun d hd => hL d (by simp [hd])
    rw [evh2]; positivity

/-- All Bernstein coefficients on the unit square are non-negative. -/
def check (L : List (List ℤ)) : Bool := (hom2 L).all fun l => (hom l).all fun c => decide (0 ≤ c)

theorem ev2_nonneg {L : List (List ℤ)} (hL : check L = true) {y Y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hY : 0 ≤ Y)
    (hY1 : Y ≤ 1) : 0 ≤ ev2 L y Y := by
  rw [← evh2_hom2 L y (1 - y) Y (by ring)]
  refine evh2_nonneg _ (fun l hl => ev_nonneg l (fun c hc => ?_) hY hY1) hy (by linarith)
  simp only [check, List.all_eq_true, decide_eq_true_eq] at hL
  exact hL l hl c hc

/-! ## The polynomials of Proposition 10 -/

/-- The product with an integer. -/
def scale (c : ℤ) (L : List (List ℤ)) : List (List ℤ) := smul2 [c] L

theorem ev2_scale (c : ℤ) (L : List (List ℤ)) (y Y : ℝ) : ev2 (scale c L) y Y = c * ev2 L y Y := by
  rw [scale, ev2_smul]; simp [ev]

private def pK : List (List ℤ) := [[10, -12, 12, -5], [-20, 18, -5], [15, -14], [-6]]
private def pKz : List (List ℤ) := [[20, -18, 5], [-30, 28], [18]]
private def pKZ : List (List ℤ) := [[12, -24, 15], [-18, 10], [14]]
private def pD : List (List ℤ) := [[0, -1], [1]]
private def pT : List (List ℤ) := [[1], [20]]
private def pq : List (List ℤ) := add2 (scale 2 pK) (mul2 pD pKZ)
private def pα : List (List ℤ) := add2 (scale 2 pK) (add2 [[-20]] (scale (-1) (mul2 pD pKz)))
private def pq2 : List (List ℤ) := mul2 pq pq
private def pβ : List (List ℤ) := add2 (scale 13 pq) (add2 [[-260]] (scale (-1) (mul2 pD pq2)))
private def pQ : List (List ℤ) := add2 (scale 13 pT) (add2 [[-13]] (mul2 pD pβ))
private def pT2 : List (List ℤ) := mul2 pT pT
private def pT3 : List (List ℤ) := mul2 pT2 pT
private def pα2 : List (List ℤ) := mul2 pα pα
private def pDα : List (List ℤ) := mul2 pD pα
private def pH : List (List ℤ) :=
  add2 (mul2 (mul2 pT3 pT) (add2 (scale 1056250 (add2 pKz pKZ)) (scale (-81250) pq2)))
    (add2 (mul2 pT3 (add2 (scale 3125 (mul2 pβ pβ)) (scale (-845000) pα2)))
      (mul2 (mul2 pα2 pDα) (add2 (scale (-338000) pT2)
        (add2 (scale (-67600) (mul2 pT pDα)) (scale (-5408) (mul2 pDα pDα))))))

private theorem check_pQ : check pQ = true := by decide +kernel

private theorem check_pH : check pH = true := by decide +kernel

/-- The function `K` of equation (29), with `y = 1 - z` and `Y = 1 - Z`. -/
@[expose] def K (y Y : ℝ) : ℝ :=
  10 - 12 * Y + 12 * Y ^ 2 - 5 * Y ^ 3 - 20 * y + 18 * y * Y - 5 * y * Y ^ 2 + 15 * y ^ 2 - 14 * y ^ 2 * Y - 6 * y ^ 3

/-- The derivative of `K` with respect to `z = 1 - y`. -/
@[expose] def Kz (y Y : ℝ) : ℝ := 20 - 18 * Y + 5 * Y ^ 2 - 30 * y + 28 * y * Y + 18 * y ^ 2

/-- The derivative of `K` with respect to `Z = 1 - Y`. -/
@[expose] def KZ (y Y : ℝ) : ℝ := 12 - 24 * Y + 15 * Y ^ 2 - 18 * y + 10 * y * Y + 14 * y ^ 2

/-- The two inequalities `Q ≥ 1` and `(T + Δ a)⁵ ≤ T³ Q²` on the unit square. -/
theorem certificate {y Y q a Q : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hY : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hq : q = 2 * K y Y + (y - Y) * KZ y Y) (ha : a = 2 / 5 * (2 * K y Y - 20 - (y - Y) * Kz y Y))
    (hQ : Q = 1 + 20 * y + (y - Y) * (q - 20 - (y - Y) * q ^ 2 / 13)) :
    1 ≤ Q ∧ (1 + 20 * y + (y - Y) * a) ^ 5 ≤ (1 + 20 * y) ^ 3 * Q ^ 2 := by
  have eK : ev2 pK y Y = K y Y := by simp only [pK, ev2, ev, K]; push_cast; ring
  have eKz : ev2 pKz y Y = Kz y Y := by simp only [pKz, ev2, ev, Kz]; push_cast; ring
  have eKZ : ev2 pKZ y Y = KZ y Y := by simp only [pKZ, ev2, ev, KZ]; push_cast; ring
  have eD : ev2 pD y Y = y - Y := by simp only [pD, ev2, ev]; push_cast; ring
  have eT : ev2 pT y Y = 1 + 20 * y := by simp only [pT, ev2, ev]; push_cast; ring
  have ec : ∀ c : ℤ, ev2 [[c]] y Y = c := fun c => by simp [ev2, ev]
  have h1 := ev2_nonneg check_pQ hy hy1 hY hY1
  have h2 := ev2_nonneg check_pH hy hy1 hY hY1
  simp only [pQ, pH, pT3, pT2, pα2, pDα, pβ, pq2, pα, pq, ev2_add, ev2_mul, ev2_scale, eK, eKz, eKZ, eD, eT, ec]
    at h1 h2
  push_cast at h1 h2
  generalize K y Y = k at *
  generalize Kz y Y = kz at *
  generalize KZ y Y = kZ at *
  generalize y - Y = D at *
  generalize 1 + 20 * y = T at *
  constructor
  · subst hQ hq; linarith
  · have key : T ^ 3 * Q ^ 2 - (T + D * a) ^ 5 = D ^ 2 * (T ^ 4 * (2 * kz + 2 * kZ - 2 * q ^ 2 / 13)
        + T ^ 3 * ((q - 20 - D * q ^ 2 / 13) ^ 2 - 10 * a ^ 2) - 10 * T ^ 2 * D * a ^ 3 - 5 * T * D ^ 2 * a ^ 4
        - D ^ 3 * a ^ 5) := by
      subst hQ
      have h5 : 2 * (q - 20 - D * q ^ 2 / 13) - 5 * a = D * (2 * kz + 2 * kZ - 2 * q ^ 2 / 13) := by
        subst ha hq; ring
      linear_combination D * T ^ 4 * h5
    have hH : 0 ≤ T ^ 4 * (2 * kz + 2 * kZ - 2 * q ^ 2 / 13)
        + T ^ 3 * ((q - 20 - D * q ^ 2 / 13) ^ 2 - 10 * a ^ 2) - 10 * T ^ 2 * D * a ^ 3 - 5 * T * D ^ 2 * a ^ 4
        - D ^ 3 * a ^ 5 := by
      obtain ⟨α, hα⟩ : ∃ α, α = 2 * k - 20 - D * kz := ⟨_, rfl⟩
      rw [← hα] at ha
      have e1 : 2 * k + D * kZ = q := hq.symm
      have e2 : 2 * k + (-20 + -1 * (D * kz)) = α := by rw [hα]; ring
      rw [e1, e2] at h2
      subst ha
      nlinarith [h2]
    have := mul_nonneg (sq_nonneg D) hH
    linarith

end PlasmaEnergy.Certificate
