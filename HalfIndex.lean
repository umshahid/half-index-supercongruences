/-
Half-index values of balanced factorial ratios: integrality and the `p^(3r)` supercongruence.

Prepared with AI assistance (Claude, Anthropic); see the accompanying write-up for prior
work and for how the file was checked.
-/

import Mathlib

open Real
open Nat

/-- The half-index value `F(N/2)` of the factorial ratio with numerator slopes `u` and
denominator slopes `v`:
$$\frac{\prod_{c \in u} \Gamma(cN/2 + 1)}{\prod_{c \in v} \Gamma(cN/2 + 1)}.$$ -/
noncomputable def halfIndex (u v : List ℕ) (N : ℕ) : ℝ :=
  (u.map fun c : ℕ => Real.Gamma ((c : ℝ) * (N : ℝ) / 2 + 1)).prod /
    (v.map fun c : ℕ => Real.Gamma ((c : ℝ) * (N : ℝ) / 2 + 1)).prod

/- ### Core lemmas, part 1: units modulo `p^K`, the `p`-free factorial, second-order products

Everything in this file was written for it. -/

namespace HI

open Finset

variable {p : ℕ}

/-- `m` if `p ∤ m`, and `1` if `p ∣ m`. -/
def unitPart (p m : ℕ) : ℕ := if p ∣ m then 1 else m

/-- The product of the integers in `[1, M]` that are prime to `p`. -/
def pf (p M : ℕ) : ℕ := ∏ i ∈ range M, unitPart p (i + 1)

/-- The inverse of `m` modulo `p^K` if `p ∤ m`, and `0` if `p ∣ m`. -/
def uinv (p K m : ℕ) : ZMod (p ^ K) := if p ∣ m then 0 else ((m : ℕ) : ZMod (p ^ K))⁻¹

/-- `1` if `p ∣ m` and `2` otherwise: the factor of two in `unitPart p (2 m)`. -/
def twoPart (p m : ℕ) : ℕ := if p ∣ m then 1 else 2

/-- `1` if `p ∣ m` and `-1` otherwise: the sign in `N - m ≡ -m` when `p ∣ N`. -/
def sgn (p K m : ℕ) : ZMod (p ^ K) := if p ∣ m then 1 else -1

lemma coprime_of_not_dvd (hp : p.Prime) {m : ℕ} (h : ¬ p ∣ m) : Nat.Coprime m p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm

lemma unitPart_of_dvd {m : ℕ} (h : p ∣ m) : unitPart p m = 1 := if_pos h

lemma unitPart_of_not_dvd {m : ℕ} (h : ¬ p ∣ m) : unitPart p m = m := if_neg h

lemma unitPart_coprime (hp : p.Prime) (m : ℕ) : Nat.Coprime (unitPart p m) p := by
  rcases Classical.em (p ∣ m) with h | h
  · rw [unitPart_of_dvd h]
    simp
  · rw [unitPart_of_not_dvd h]
    exact coprime_of_not_dvd hp h

lemma isUnit_natCast (K : ℕ) {m : ℕ} (hm : Nat.Coprime m p) :
    IsUnit ((m : ℕ) : ZMod (p ^ K)) :=
  (ZMod.isUnit_iff_coprime m (p ^ K)).2 (Nat.Coprime.pow_right K hm)

lemma pf_coprime (hp : p.Prime) (M : ℕ) : Nat.Coprime (pf p M) p :=
  Nat.Coprime.prod_left fun i _ => unitPart_coprime hp (i + 1)

lemma isUnit_pf (hp : p.Prime) (K M : ℕ) : IsUnit ((pf p M : ℕ) : ZMod (p ^ K)) :=
  isUnit_natCast K (pf_coprime hp M)

lemma not_dvd_small (hp5 : 5 ≤ p) {a : ℕ} (ha : 0 < a) (ha4 : a < 5) : ¬ p ∣ a := fun h => by
  have := Nat.le_of_dvd ha h
  omega

lemma pow_mod_two (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ) : p ^ r % 2 = 1 := by
  have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  rw [Nat.pow_mod, h2]
  simp

lemma isUnit_two (hp : p.Prime) (hp5 : 5 ≤ p) (K : ℕ) : IsUnit (2 : ZMod (p ^ K)) := by
  have h := isUnit_natCast K
    (coprime_of_not_dvd hp (not_dvd_small hp5 (a := 2) (by norm_num) (by norm_num)))
  simpa using h

lemma uinv_of_dvd (K : ℕ) {m : ℕ} (h : p ∣ m) : uinv p K m = 0 := if_pos h

lemma uinv_zero (K : ℕ) : uinv p K 0 = 0 := uinv_of_dvd K (dvd_zero p)

lemma mul_uinv (hp : p.Prime) (K : ℕ) {m : ℕ} (h : ¬ p ∣ m) :
    ((m : ℕ) : ZMod (p ^ K)) * uinv p K m = 1 := by
  unfold uinv
  rw [if_neg h]
  exact ZMod.mul_inv_of_unit _ (isUnit_natCast K (coprime_of_not_dvd hp h))

lemma two_mul_uinv_two (hp : p.Prime) (hp5 : 5 ≤ p) (K : ℕ) :
    (2 : ZMod (p ^ K)) * uinv p K 2 = 1 := by
  have h := mul_uinv hp K (not_dvd_small hp5 (a := 2) (by norm_num) (by norm_num))
  push_cast at h
  exact h

lemma three_mul_uinv_three (hp : p.Prime) (hp5 : 5 ≤ p) (K : ℕ) :
    (3 : ZMod (p ^ K)) * uinv p K 3 = 1 := by
  have h := mul_uinv hp K (not_dvd_small hp5 (a := 3) (by norm_num) (by norm_num))
  push_cast at h
  exact h

/-- `m` if `p ∣ m`, and `1` otherwise: the complement of `unitPart`. -/
def pPart (p m : ℕ) : ℕ := if p ∣ m then m else 1

lemma pPart_mul_unitPart (p m : ℕ) : pPart p m * unitPart p m = m := by
  unfold pPart unitPart
  split_ifs <;> simp

/-- The multiples of `p` in `[1, M]` multiply to `p^⌊M/p⌋ · ⌊M/p⌋!`. -/
lemma prod_pPart (p M : ℕ) :
    ∏ i ∈ range M, pPart p (i + 1) = p ^ (M / p) * (M / p).factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, ih]
    by_cases h : p ∣ M + 1
    · have hdiv : (M + 1) / p = M / p + 1 := by rw [Nat.succ_div, if_pos h]
      have hval : pPart p (M + 1) = p * (M / p + 1) := by
        rw [← hdiv, Nat.mul_div_cancel' h]
        exact if_pos h
      rw [hdiv, hval, Nat.factorial_succ, pow_succ]
      ring
    · have hdiv : (M + 1) / p = M / p := by rw [Nat.succ_div, if_neg h, add_zero]
      have hval : pPart p (M + 1) = 1 := if_neg h
      rw [hdiv, hval, mul_one]

/-- `M! = p^⌊M/p⌋ · ⌊M/p⌋! · pf p M`: split `∏ (i+1)` into multiples and non-multiples. -/
lemma fact_split (p M : ℕ) :
    M.factorial = p ^ (M / p) * (M / p).factorial * pf p M := by
  rw [← prod_pPart p M, ← Finset.prod_range_add_one_eq_factorial]
  unfold pf
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (pPart_mul_unitPart p (i + 1)).symm

lemma pf_add (A B : ℕ) :
    pf p (A + B) = pf p A * ∏ i ∈ range B, unitPart p (A + (i + 1)) := by
  unfold pf
  rw [prod_range_add]
  congr 1

lemma dvd_two_mul_iff (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) : p ∣ 2 * m ↔ p ∣ m :=
  ⟨fun h => ((Nat.Prime.dvd_mul hp).1 h).resolve_left
      (not_dvd_small hp5 (by norm_num) (by norm_num)),
    fun h => Dvd.dvd.mul_left h 2⟩

lemma unitPart_two_mul (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    unitPart p (2 * m) = twoPart p m * unitPart p m := by
  unfold unitPart twoPart
  by_cases h : p ∣ m
  · rw [if_pos ((dvd_two_mul_iff hp hp5 m).2 h), if_pos h, if_pos h]
  · rw [if_neg (mt (dvd_two_mul_iff hp hp5 m).1 h), if_neg h, if_neg h]

lemma uinv_two_mul (hp : p.Prime) (hp5 : 5 ≤ p) (K m : ℕ) :
    uinv p K (2 * m) = uinv p K 2 * uinv p K m := by
  by_cases h : p ∣ m
  · rw [uinv_of_dvd K h, uinv_of_dvd K ((dvd_two_mul_iff hp hp5 m).2 h), mul_zero]
  · have e1 := mul_uinv hp K (mt (dvd_two_mul_iff hp hp5 m).1 h)
    have e2 := two_mul_uinv_two hp hp5 K
    have e3 := mul_uinv hp K h
    push_cast at e1
    linear_combination (uinv p K 2 * uinv p K m) * e1
      - (uinv p K (2 * m) * ((m : ZMod (p ^ K)) * uinv p K m)) * e2 - (uinv p K (2 * m)) * e3

/-- Adding a multiple of `p` to the argument changes the inverse by a multiple of it. -/
lemma uinv_add (hp : p.Prime) (K : ℕ) {D : ℕ} (hD : p ∣ D) (a : ℕ) :
    uinv p K a = uinv p K (a + D) + (D : ZMod (p ^ K)) * (uinv p K a * uinv p K (a + D)) := by
  have hiff : p ∣ a + D ↔ p ∣ a := (Nat.dvd_add_iff_left hD).symm
  by_cases h : p ∣ a
  · rw [uinv_of_dvd K h, uinv_of_dvd K (hiff.2 h)]; simp
  · have e1 := mul_uinv hp K h
    have e2 := mul_uinv hp K (mt hiff.1 h)
    push_cast at e2
    linear_combination (-(uinv p K a)) * e2 + (uinv p K (a + D)) * e1

/-- If `p ∣ a + b` then `1/a + 1/b = (a + b)/(ab)`. -/
lemma uinv_add_uinv (hp : p.Prime) (K : ℕ) {a b : ℕ} (hab : p ∣ a + b) :
    uinv p K a + uinv p K b =
      ((a + b : ℕ) : ZMod (p ^ K)) * (uinv p K a * uinv p K b) := by
  rcases Classical.em (p ∣ a) with ha | ha
  · have hb : p ∣ b := (Nat.dvd_add_right ha).1 hab
    simp [uinv_of_dvd K ha, uinv_of_dvd K hb]
  · have hb : ¬ p ∣ b := fun h => ha ((Nat.dvd_add_left h).1 hab)
    have ea := mul_uinv hp K ha
    have eb := mul_uinv hp K hb
    rw [Nat.cast_add]
    linear_combination (-(uinv p K b)) * ea - (uinv p K a) * eb

/-- Reflection: `1/m + 1/(N-m) = N/(m(N-m))` when `p ∣ N`. -/
lemma uinv_refl (hp : p.Prime) (K : ℕ) {N m : ℕ} (hN : p ∣ N) (hm : m ≤ N) :
    uinv p K m + uinv p K (N - m) =
      (N : ZMod (p ^ K)) * (uinv p K m * uinv p K (N - m)) := by
  have h := uinv_add_uinv hp K (a := m) (b := N - m)
    (by rw [Nat.add_sub_cancel' hm]; exact hN)
  rwa [Nat.add_sub_cancel' hm] at h

lemma cast_unitPart_add (hp : p.Prime) (K : ℕ) {A : ℕ} (hA : p ∣ A) (m : ℕ) :
    ((unitPart p (A + m) : ℕ) : ZMod (p ^ K)) =
      ((unitPart p m : ℕ) : ZMod (p ^ K)) * (1 + (A : ZMod (p ^ K)) * uinv p K m) := by
  rcases Classical.em (p ∣ m) with h | h
  · rw [unitPart_of_dvd (dvd_add hA h), unitPart_of_dvd h, uinv_of_dvd K h]
    simp
  · have h' : ¬ p ∣ A + m := fun hd => h ((Nat.dvd_add_right hA).1 hd)
    rw [unitPart_of_not_dvd h', unitPart_of_not_dvd h, Nat.cast_add]
    linear_combination (-(A : ZMod (p ^ K))) * mul_uinv hp K h

lemma cast_unitPart_sub (hp : p.Prime) (K : ℕ) {N m : ℕ} (hN : p ∣ N) (hm : m ≤ N) :
    ((unitPart p (N - m) : ℕ) : ZMod (p ^ K)) =
      sgn p K m * ((unitPart p m : ℕ) : ZMod (p ^ K)) *
        (1 + (-1) * (N : ZMod (p ^ K)) * uinv p K m) := by
  unfold unitPart sgn
  by_cases h : p ∣ m
  · rw [if_pos (Nat.dvd_sub hN h), if_pos h, if_pos h, uinv_of_dvd K h]; simp
  · have h' : ¬ p ∣ N - m := fun hd => h (by
      have := Nat.dvd_sub hN hd
      rwa [Nat.sub_sub_self hm] at this)
    rw [if_neg h', if_neg h, if_neg h, Nat.cast_sub hm]
    have e := mul_uinv hp K h
    linear_combination (-(N : ZMod (p ^ K))) * e

lemma cast_unitPart_sub_two (hp : p.Prime) (hp5 : 5 ≤ p) (K : ℕ) {N m : ℕ} (hN : p ∣ N)
    (hm : 2 * m ≤ N) :
    ((unitPart p (N - 2 * m) : ℕ) : ZMod (p ^ K)) =
      sgn p K m * ((twoPart p m : ℕ) : ZMod (p ^ K)) * ((unitPart p m : ℕ) : ZMod (p ^ K)) *
        (1 + (-(uinv p K 2)) * (N : ZMod (p ^ K)) * uinv p K m) := by
  have hs : sgn p K (2 * m) = sgn p K m := by
    unfold sgn
    by_cases h : p ∣ m
    · rw [if_pos ((dvd_two_mul_iff hp hp5 m).2 h), if_pos h]
    · rw [if_neg (mt (dvd_two_mul_iff hp hp5 m).1 h), if_neg h]
  rw [cast_unitPart_sub hp K hN hm, hs, unitPart_two_mul hp hp5, uinv_two_mul hp hp5]
  push_cast
  ring

/- #### Second-order products -/

/-- Expansion of `∏ (1 + X w_i)` to second order when `X³ = 0`. -/
lemma two_mul_prod_one_add {R : Type*} [CommRing R] (X : R) (hX : X ^ 3 = 0) (w : ℕ → R)
    (n : ℕ) :
    2 * ∏ i ∈ range n, (1 + X * w i) =
      2 + 2 * X * ∑ i ∈ range n, w i +
        X ^ 2 * ((∑ i ∈ range n, w i) ^ 2 - ∑ i ∈ range n, w i ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ, sum_range_succ]
    linear_combination (1 + X * w n) * ih
      + (w n * ((∑ i ∈ range n, w i) ^ 2 - ∑ i ∈ range n, w i ^ 2)) * hX

/-- If `X³ = 0` and `X² Σ w_i² = 0`, the product `∏ (1 + γ X w_i)` is `1 + γ y + γ² y²/2`
with `y = X Σ w_i`. -/
lemma exp_form {R : Type*} [CommRing R] (X γ : R) (w : ℕ → R) (n : ℕ) (hX : X ^ 3 = 0)
    (hsq : X ^ 2 * ∑ i ∈ range n, w i ^ 2 = 0) :
    2 * ∏ i ∈ range n, (1 + γ * X * w i) =
      2 + 2 * γ * (X * ∑ i ∈ range n, w i) + γ ^ 2 * (X * ∑ i ∈ range n, w i) ^ 2 := by
  have hX' : (γ * X) ^ 3 = 0 := by linear_combination γ ^ 3 * hX
  have e := two_mul_prod_one_add (γ * X) hX' w n
  linear_combination e - γ ^ 2 * hsq

/-- Scaling `X` by a natural number `c` raises the product to the power `c`. -/
lemma prod_scale_pow {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (X : R) (w : ℕ → R)
    (n : ℕ) (hX : X ^ 3 = 0) (hsq : X ^ 2 * ∑ i ∈ range n, w i ^ 2 = 0) (c : ℕ) :
    ∏ i ∈ range n, (1 + (c : R) * X * w i) = (∏ i ∈ range n, (1 + X * w i)) ^ c := by
  have hy : (X * ∑ i ∈ range n, w i) ^ 3 = 0 := by
    linear_combination (∑ i ∈ range n, w i) ^ 3 * hX
  have h1 := exp_form X 1 w n hX hsq
  simp only [one_mul] at h1
  induction c with
  | zero => simp
  | succ c ih =>
    have hc := exp_form X (c : R) w n hX hsq
    have hc1 := exp_form X ((c : R) + 1) w n hX hsq
    rw [pow_succ, ← ih]
    push_cast
    apply (h2.pow 2).mul_left_cancel
    linear_combination 2 * hc1 - (2 * ∏ i ∈ range n, (1 + X * w i)) * hc
      - (2 + 2 * (c : R) * (X * ∑ i ∈ range n, w i)
          + (c : R) ^ 2 * (X * ∑ i ∈ range n, w i) ^ 2) * h1
      - (2 * (c : R) + 2 * (c : R) ^ 2 + (c : R) ^ 2 * (X * ∑ i ∈ range n, w i)) * hy

/-- If the product at `-X` is `c` times the product at `-X/2`, then the product at `X`
times `c²` is `1`. Here `h` is the inverse of `2`. -/
lemma exp_two_power {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (h : R) (hh : 2 * h = 1)
    (X : R) (w : ℕ → R) (n : ℕ) (hX : X ^ 3 = 0) (hsq : X ^ 2 * ∑ i ∈ range n, w i ^ 2 = 0)
    (c : R)
    (hrel : ∏ i ∈ range n, (1 + (-1) * X * w i) = c * ∏ i ∈ range n, (1 + (-h) * X * w i)) :
    (∏ i ∈ range n, (1 + X * w i)) * c ^ 2 = 1 := by
  have hy : (X * ∑ i ∈ range n, w i) ^ 3 = 0 := by
    linear_combination (∑ i ∈ range n, w i) ^ 3 * hX
  have hE := exp_form X 1 w n hX hsq
  simp only [one_mul] at hE
  have hm := exp_form X (-1) w n hX hsq
  have hhf := exp_form X (-h) w n hX hsq
  set y := X * ∑ i ∈ range n, w i with hydef
  set E := ∏ i ∈ range n, (1 + X * w i) with hEdef
  set Dm := ∏ i ∈ range n, (1 + (-1) * X * w i) with hDm
  set Dh := ∏ i ∈ range n, (1 + (-h) * X * w i) with hDh
  -- `8 Dh = 8 - 4y + y²`
  have h8 : 8 * Dh = 8 - 4 * y + y ^ 2 := by
    linear_combination 4 * hhf + (-4 * y + y ^ 2 * (2 * h + 1)) * hh
  -- `Dh² = Dm`
  have hsq' : Dh ^ 2 = Dm := by
    apply (h2.pow 6).mul_left_cancel
    calc (2 : R) ^ 6 * Dh ^ 2 = (8 * Dh) ^ 2 := by ring
      _ = (8 - 4 * y + y ^ 2) ^ 2 := by rw [h8]
      _ = 2 ^ 6 * Dm := by linear_combination (-32) * hm + (-8 + y) * hy
  -- `E Dm = 1`
  have hEm : E * Dm = 1 := by
    apply (h2.pow 2).mul_left_cancel
    calc (2 : R) ^ 2 * (E * Dm) = (2 * E) * (2 * Dm) := by ring
      _ = (2 + 2 * 1 * y + 1 ^ 2 * y ^ 2) * (2 + 2 * (-1) * y + (-1) ^ 2 * y ^ 2) := by
          rw [hE, hm]
      _ = 2 ^ 2 * 1 := by linear_combination y * hy
  -- `Dh` is a unit and equals `c`
  have hinv : Dh * (E * Dh) = 1 := by linear_combination hEm + E * hsq'
  have hinv' : E * Dh * Dh = 1 := by linear_combination hEm + E * hsq'
  have hDhu : IsUnit Dh := ⟨⟨Dh, E * Dh, hinv, hinv'⟩, rfl⟩
  have hDhc : Dh = c := by
    apply hDhu.mul_right_cancel
    linear_combination hsq' + hrel
  rw [← hDhc]
  linear_combination hEm + E * hsq'

/- #### Reindexing products and sums over `range` -/

lemma prod_range_split_reflect {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ m ∈ range (k + k), f (m + 1) =
      (∏ i ∈ range k, f (i + 1)) * ∏ i ∈ range k, f (k + k + 1 - (i + 1)) := by
  rw [prod_range_add]
  congr 1
  refine (prod_range_reflect (fun j => f (k + j + 1)) k).symm.trans (prod_congr rfl ?_)
  intro i hi
  have hik := mem_range.1 hi
  show f (k + (k - 1 - i) + 1) = f (k + k + 1 - (i + 1))
  congr 1
  omega

lemma sum_range_split_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ m ∈ range (k + k), f (m + 1) =
      (∑ i ∈ range k, f (i + 1)) + ∑ i ∈ range k, f (k + k + 1 - (i + 1)) := by
  rw [sum_range_add]
  congr 1
  refine (sum_range_reflect (fun j => f (k + j + 1)) k).symm.trans (sum_congr rfl ?_)
  intro i hi
  have hik := mem_range.1 hi
  show f (k + (k - 1 - i) + 1) = f (k + k + 1 - (i + 1))
  congr 1
  omega

lemma prod_range_even_odd {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ m ∈ range (k + k), f (m + 1) =
      (∏ i ∈ range k, f (2 * (i + 1))) * ∏ i ∈ range k, f (k + k + 1 - 2 * (i + 1)) := by
  have hpair : ∀ j : ℕ, ∏ m ∈ range (j + j), f (m + 1) =
      (∏ i ∈ range j, f (2 * (i + 1))) * ∏ i ∈ range j, f (2 * i + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + (j + 1) = j + j + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        prod_range_succ, prod_range_succ, show j + j + 1 + 1 = 2 * (j + 1) by ring,
        show j + j + 1 = 2 * j + 1 by ring]
      ac_rfl
  rw [hpair k]
  congr 1
  refine (prod_range_reflect (fun j => f (2 * j + 1)) k).symm.trans (prod_congr rfl ?_)
  intro i hi
  have hik := mem_range.1 hi
  show f (2 * (k - 1 - i) + 1) = f (k + k + 1 - 2 * (i + 1))
  congr 1
  omega

/-- A sum over `range n` is unchanged by a shift when the two end terms vanish. -/
lemma sum_range_shift {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) (h0 : g 0 = 0)
    (hn : g n = 0) : ∑ i ∈ range n, g (i + 1) = ∑ i ∈ range n, g i := by
  have e := sum_range_succ' g n
  have e' := sum_range_succ g n
  rw [h0, add_zero] at e
  rw [hn, add_zero] at e'
  exact e.symm.trans e'

/-- Reflection `j ↦ q - j` of a sum over `range q` whose end terms vanish. -/
lemma sum_range_reflect_sub {M : Type*} [AddCommMonoid M] (g : ℕ → M) (q : ℕ) (h0 : g 0 = 0)
    (hq : g q = 0) : ∑ j ∈ range q, g (q - j) = ∑ j ∈ range q, g j :=
  calc ∑ j ∈ range q, g (q - j) = ∑ j ∈ range q, g (q - 1 - j + 1) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.1 hj
        congr 1
        omega
    _ = ∑ j ∈ range q, g (j + 1) := sum_range_reflect (fun j => g (j + 1)) q
    _ = ∑ j ∈ range q, g j := sum_range_shift g q h0 hq

/-- Multiplication by `2` permutes the residues modulo an odd `q`. -/
lemma sum_range_double_mod {M : Type*} [AddCommMonoid M] (q : ℕ) (hq : q % 2 = 1)
    (g : ℕ → M) : ∑ a ∈ range q, g ((2 * a) % q) = ∑ b ∈ range q, g b := by
  have hqpos : 0 < q := by omega
  obtain ⟨c, h2c⟩ : ∃ c, 2 * c = q + 1 := ⟨(q + 1) / 2, by omega⟩
  refine sum_nbij' (fun a => (2 * a) % q) (fun b => (c * b) % q) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact mem_range.2 (Nat.mod_lt _ hqpos)
  · intro b _
    exact mem_range.2 (Nat.mod_lt _ hqpos)
  · intro a ha
    have ha' := mem_range.1 ha
    show (c * ((2 * a) % q)) % q = a
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm c 2, h2c, add_mul,
      one_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
  · intro b hb
    have hb' := mem_range.1 hb
    show (2 * ((c * b) % q)) % q = b
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, h2c, add_mul, one_mul,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
  · intro a _
    rfl

/- ### Core lemmas, part 2: inverse power sums and the block congruence

Throughout, `q = p^r` and the ring is `ZMod (p^(3r))`, so `q³ = 0`. The two facts needed are
`q² Σ_{m<q} 1/m² = 0` and `q Σ_{m<q} 1/m = 0` (sums over `m` prime to `p`). The first comes
from the substitution `m ↦ 2m`, which permutes the residues and multiplies the sum by `1/4`;
the second follows from the first by pairing `m` with `q - m`. -/

lemma sq_uinv_refl (hp : p.Prime) (K : ℕ) {N m : ℕ} (hN : p ∣ N) (hm : m ≤ N)
    (hN3 : (N : ZMod (p ^ K)) ^ 3 = 0) :
    (N : ZMod (p ^ K)) ^ 2 * uinv p K (N - m) ^ 2 = (N : ZMod (p ^ K)) ^ 2 * uinv p K m ^ 2 := by
  have e := uinv_refl hp K hN hm
  linear_combination ((N : ZMod (p ^ K)) ^ 2 * (uinv p K (N - m) - uinv p K m)) * e
    + ((uinv p K (N - m) - uinv p K m) * uinv p K m * uinv p K (N - m)) * hN3

lemma sq_uinv_add (hp : p.Prime) (K : ℕ) {D : ℕ} (hD : p ∣ D) (X : ZMod (p ^ K))
    (hXD : X ^ 2 * (D : ZMod (p ^ K)) = 0) (a : ℕ) :
    X ^ 2 * uinv p K (a + D) ^ 2 = X ^ 2 * uinv p K a ^ 2 := by
  have e := uinv_add hp K hD a
  linear_combination (-(X ^ 2 * (uinv p K a + uinv p K (a + D)))) * e
    - (uinv p K a * uinv p K (a + D) * (uinv p K a + uinv p K (a + D))) * hXD

section block

variable {r : ℕ}

local notation "Q" => ((p ^ r : ℕ) : ZMod (p ^ (3 * r)))

lemma cast_pow_cube (p r : ℕ) : ((p ^ r : ℕ) : ZMod (p ^ (3 * r))) ^ 3 = 0 := by
  have e : (p ^ r) ^ 3 = p ^ (3 * r) := by rw [← pow_mul, mul_comm]
  have h : (((p ^ r) ^ 3 : ℕ) : ZMod (p ^ (3 * r))) = 0 := by
    rw [e]
    exact ZMod.natCast_self _
  exact_mod_cast h

lemma sq_uinv_mod (hp : p.Prime) (hr : 0 < r) (b : ℕ) :
    Q ^ 2 * uinv p (3 * r) b ^ 2 = Q ^ 2 * uinv p (3 * r) (b % p ^ r) ^ 2 := by
  have hD : p ∣ p ^ r * (b / p ^ r) := Dvd.dvd.mul_right (dvd_pow_self p hr.ne') _
  have hXD : Q ^ 2 * ((p ^ r * (b / p ^ r) : ℕ) : ZMod (p ^ (3 * r))) = 0 := by
    rw [Nat.cast_mul]
    linear_combination ((b / p ^ r : ℕ) : ZMod (p ^ (3 * r))) * cast_pow_cube p r
  have e := sq_uinv_add hp (3 * r) hD _ hXD (b % p ^ r)
  rw [Nat.mod_add_div] at e
  exact e

/-- `q² Σ_{m<q} 1/m² = 0`. -/
lemma sum_sq_uinv_block (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) :
    Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2 = 0 := by
  have hodd : p ^ r % 2 = 1 := pow_mod_two hp hp5 r
  have hperm : ∑ a ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) ((2 * a) % p ^ r) ^ 2 =
      ∑ b ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) b ^ 2 :=
    sum_range_double_mod (p ^ r) hodd (fun b => Q ^ 2 * uinv p (3 * r) b ^ 2)
  have hstep : ∀ a ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) ((2 * a) % p ^ r) ^ 2 =
      uinv p (3 * r) 2 ^ 2 * (Q ^ 2 * uinv p (3 * r) a ^ 2) := by
    intro a _
    rw [← sq_uinv_mod hp hr, uinv_two_mul hp hp5]
    ring
  have key : Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2 =
      uinv p (3 * r) 2 ^ 2 * (Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2) :=
    calc Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2
        = ∑ b ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) b ^ 2 := by rw [mul_sum]
      _ = ∑ a ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) ((2 * a) % p ^ r) ^ 2 := hperm.symm
      _ = ∑ a ∈ range (p ^ r), uinv p (3 * r) 2 ^ 2 * (Q ^ 2 * uinv p (3 * r) a ^ 2) :=
          sum_congr rfl hstep
      _ = uinv p (3 * r) 2 ^ 2 * ∑ a ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) a ^ 2 := by
          rw [mul_sum]
      _ = uinv p (3 * r) 2 ^ 2 * (Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2) := by
          congr 1
          rw [mul_sum]
  have e2 := two_mul_uinv_two hp hp5 (3 * r)
  have e3 := three_mul_uinv_three hp hp5 (3 * r)
  have h3S : 3 * (Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2) = 0 := by
    linear_combination 4 * key
      + ((Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2) * (2 * uinv p (3 * r) 2 + 1)) * e2
  calc Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2
      = (3 * uinv p (3 * r) 3) * (Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2) := by
        rw [e3, one_mul]
    _ = uinv p (3 * r) 3 * (3 * (Q ^ 2 * ∑ m ∈ range (p ^ r), uinv p (3 * r) m ^ 2)) := by ring
    _ = 0 := by rw [h3S, mul_zero]

/-- `q Σ_{m<q} 1/m = 0`. -/
lemma sum_uinv_block (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) :
    Q * ∑ m ∈ range (p ^ r), uinv p (3 * r) m = 0 := by
  have hq : p ∣ p ^ r := dvd_pow_self p hr.ne'
  have hQ3 := cast_pow_cube p r
  have hD := sum_sq_uinv_block hp hp5 hr
  have hrefl : ∑ j ∈ range (p ^ r), uinv p (3 * r) (p ^ r - j) =
      ∑ j ∈ range (p ^ r), uinv p (3 * r) j :=
    sum_range_reflect_sub (fun m => uinv p (3 * r) m) (p ^ r) (uinv_zero _) (uinv_of_dvd _ hq)
  have hterm : ∀ j ∈ range (p ^ r),
      Q * (uinv p (3 * r) j + uinv p (3 * r) (p ^ r - j)) = -(Q ^ 2 * uinv p (3 * r) j ^ 2) := by
    intro j hj
    have e := uinv_refl hp (3 * r) hq (mem_range.1 hj).le
    linear_combination (Q + Q ^ 2 * uinv p (3 * r) j) * e
      + (uinv p (3 * r) j ^ 2 * uinv p (3 * r) (p ^ r - j)) * hQ3
  have hsum : Q * ∑ j ∈ range (p ^ r), (uinv p (3 * r) j + uinv p (3 * r) (p ^ r - j)) = 0 := by
    rw [mul_sum, sum_congr rfl hterm, sum_neg_distrib, ← mul_sum, hD, neg_zero]
  rw [sum_add_distrib, hrefl] at hsum
  have e2 := two_mul_uinv_two hp hp5 (3 * r)
  linear_combination (uinv p (3 * r) 2) * hsum
    - (Q * ∑ m ∈ range (p ^ r), uinv p (3 * r) m) * e2

/-- Shifting a full block by a multiple of `q` multiplies its `p`-free product by `1`. -/
lemma prod_one_add_block (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) (M : ℕ) :
    ∏ i ∈ range (p ^ r),
      (1 + ((M * p ^ r : ℕ) : ZMod (p ^ (3 * r))) * uinv p (3 * r) (i + 1)) = 1 := by
  have hq : p ∣ p ^ r := dvd_pow_self p hr.ne'
  have hQ3 := cast_pow_cube p r
  have s1 : ∑ i ∈ range (p ^ r), uinv p (3 * r) (i + 1) =
      ∑ i ∈ range (p ^ r), uinv p (3 * r) i :=
    sum_range_shift (fun m => uinv p (3 * r) m) (p ^ r) (uinv_zero _) (uinv_of_dvd _ hq)
  have s2 : ∑ i ∈ range (p ^ r), uinv p (3 * r) (i + 1) ^ 2 =
      ∑ i ∈ range (p ^ r), uinv p (3 * r) i ^ 2 :=
    sum_range_shift (fun m => uinv p (3 * r) m ^ 2) (p ^ r) (by simp [uinv_zero])
      (by simp [uinv_of_dvd _ hq])
  have h1 := sum_uinv_block hp hp5 hr
  have h2 := sum_sq_uinv_block hp hp5 hr
  rw [Nat.cast_mul]
  have hX : ((M : ZMod (p ^ (3 * r))) * Q) ^ 3 = 0 := by
    linear_combination ((M : ZMod (p ^ (3 * r))) ^ 3) * hQ3
  have e : 2 * ∏ i ∈ range (p ^ r), (1 + (M : ZMod (p ^ (3 * r))) * Q * uinv p (3 * r) (i + 1)) =
      2 + 2 * ((M : ZMod (p ^ (3 * r))) * Q) * ∑ i ∈ range (p ^ r), uinv p (3 * r) (i + 1) +
        ((M : ZMod (p ^ (3 * r))) * Q) ^ 2 *
          ((∑ i ∈ range (p ^ r), uinv p (3 * r) (i + 1)) ^ 2 -
            ∑ i ∈ range (p ^ r), uinv p (3 * r) (i + 1) ^ 2) :=
    two_mul_prod_one_add _ hX (fun i => uinv p (3 * r) (i + 1)) (p ^ r)
  rw [s1, s2] at e
  apply (isUnit_two hp hp5 (3 * r)).mul_left_cancel
  linear_combination e
    + (2 * (M : ZMod (p ^ (3 * r)))
        + (M : ZMod (p ^ (3 * r))) ^ 2 * Q * ∑ m ∈ range (p ^ r), uinv p (3 * r) m) * h1
    - ((M : ZMod (p ^ (3 * r))) ^ 2) * h2

/-- The block congruence: `pf (M q) ≡ pf(q)^M (mod p^(3r))`. -/
lemma pf_block (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) (M : ℕ) :
    ((pf p (M * p ^ r) : ℕ) : ZMod (p ^ (3 * r))) =
      ((pf p (p ^ r) : ℕ) : ZMod (p ^ (3 * r))) ^ M := by
  induction M with
  | zero => simp [pf]
  | succ M ih =>
    have hq : p ∣ M * p ^ r := Dvd.dvd.mul_left (dvd_pow_self p hr.ne') M
    have hpt : ∀ i ∈ range (p ^ r),
        ((unitPart p (M * p ^ r + (i + 1)) : ℕ) : ZMod (p ^ (3 * r))) =
          ((unitPart p (i + 1) : ℕ) : ZMod (p ^ (3 * r))) *
            (1 + ((M * p ^ r : ℕ) : ZMod (p ^ (3 * r))) * uinv p (3 * r) (i + 1)) :=
      fun i _ => cast_unitPart_add hp (3 * r) hq (i + 1)
    have hq1 : ((pf p (p ^ r) : ℕ) : ZMod (p ^ (3 * r))) =
        ∏ i ∈ range (p ^ r), ((unitPart p (i + 1) : ℕ) : ZMod (p ^ (3 * r))) := by
      unfold pf
      rw [Nat.cast_prod]
    rw [show (M + 1) * p ^ r = M * p ^ r + p ^ r by ring, pf_add, Nat.cast_mul, ih,
      Nat.cast_prod, prod_congr rfl hpt, prod_mul_distrib, prod_one_add_block hp hp5 hr M,
      mul_one, ← hq1, pow_succ]

/-- `q² Σ_{m<nq} 1/m² = 0`. -/
lemma sum_sq_uinv_blocks (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) (n : ℕ) :
    Q ^ 2 * ∑ m ∈ range (n * p ^ r), uinv p (3 * r) m ^ 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : p ∣ n * p ^ r := Dvd.dvd.mul_left (dvd_pow_self p hr.ne') n
    have hXD : Q ^ 2 * ((n * p ^ r : ℕ) : ZMod (p ^ (3 * r))) = 0 := by
      rw [Nat.cast_mul]
      linear_combination (n : ZMod (p ^ (3 * r))) * cast_pow_cube p r
    have hblock : ∑ i ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) (n * p ^ r + i) ^ 2 =
        ∑ i ∈ range (p ^ r), Q ^ 2 * uinv p (3 * r) i ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [add_comm (n * p ^ r) i]
      exact sq_uinv_add hp (3 * r) hD _ hXD i
    rw [show (n + 1) * p ^ r = n * p ^ r + p ^ r by ring, sum_range_add, mul_add, ih, zero_add,
      mul_sum, hblock, ← mul_sum]
    exact sum_sq_uinv_block hp hp5 hr

/-- For `N = 2k+1 = n q`: `N² Σ_{i≤k} 1/i² = 0`. -/
lemma sum_sq_uinv_half (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) {k n : ℕ}
    (hN : 2 * k + 1 = n * p ^ r) :
    ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * ∑ i ∈ range k, uinv p (3 * r) (i + 1) ^ 2 = 0 := by
  have hkk : 2 * k + 1 = k + k + 1 := by ring
  have hdvd : p ∣ k + k + 1 := by
    rw [← hkk, hN]
    exact Dvd.dvd.mul_left (dvd_pow_self p hr.ne') n
  have hcast : ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) = (n : ZMod (p ^ (3 * r))) * Q := by
    rw [← hkk, hN, Nat.cast_mul]
  have hN3 : ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 3 = 0 := by
    rw [hcast]
    linear_combination ((n : ZMod (p ^ (3 * r))) ^ 3) * cast_pow_cube p r
  have hfull : ∑ m ∈ range (k + k + 1),
      ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) m ^ 2 = 0 := by
    have h := sum_sq_uinv_blocks hp hp5 hr n
    rw [← hN, hkk] at h
    rw [← mul_sum, hcast]
    linear_combination ((n : ZMod (p ^ (3 * r))) ^ 2) * h
  have hsplit : ∑ m ∈ range (k + k),
      ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (m + 1) ^ 2 =
      (∑ i ∈ range k, ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (i + 1) ^ 2) +
        ∑ i ∈ range k,
          ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (k + k + 1 - (i + 1)) ^ 2 :=
    sum_range_split_reflect
      (fun m => ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) m ^ 2) k
  have hreflsum : ∑ i ∈ range k,
      ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (k + k + 1 - (i + 1)) ^ 2 =
      ∑ i ∈ range k, ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (i + 1) ^ 2 := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.1 hi
    exact sq_uinv_refl hp (3 * r) hdvd (by omega) hN3
  have hsucc : ∑ m ∈ range (k + k + 1),
      ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) m ^ 2 =
      (∑ m ∈ range (k + k),
        ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (m + 1) ^ 2) +
        ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) 0 ^ 2 :=
    sum_range_succ'
      (fun m => ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) m ^ 2) (k + k)
  rw [hsplit, hreflsum, uinv_zero, hfull] at hsucc
  have e2 := two_mul_uinv_two hp hp5 (3 * r)
  rw [hkk, mul_sum]
  linear_combination (-(uinv p (3 * r) 2)) * hsucc
    - (∑ i ∈ range k, ((k + k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * uinv p (3 * r) (i + 1) ^ 2) * e2

end block

/- ### Core lemmas, part 3: the odd index

For `N = 2k+1` divisible by `p`, the `p`-free part of `(2k)!` is computed twice: once by
pairing `i` with `N - i`, once by separating the even numbers `2i` from the odd numbers
`N - 2i`. Comparing the two gives
`∏_{i≤k} (1 - N/i) = 4^(k - ⌊k/p⌋) ∏_{i≤k} (1 - N/(2i))` (products over `i` prime to `p`),
and from this the power of two in the half-index congruence. -/

/-- The power of two contributed by the integers in `[1, k]` prime to `p`. -/
def twoProd (p k : ℕ) : ℕ := ∏ i ∈ range k, twoPart p (i + 1)

/-- The sign `(-1)^(number of integers in [1, k] prime to p)`. -/
def sgnProd (p K k : ℕ) : ZMod (p ^ K) := ∏ i ∈ range k, sgn p K (i + 1)

lemma twoProd_mul (p M : ℕ) : twoProd p M * 2 ^ (M / p) = 2 ^ M := by
  unfold twoProd
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ]
    by_cases h : p ∣ M + 1
    · have hdiv : (M + 1) / p = M / p + 1 := by rw [Nat.succ_div, if_pos h]
      have ht : twoPart p (M + 1) = 1 := if_pos h
      rw [hdiv, ht, pow_succ, pow_succ, ← ih]
      ring
    · have hdiv : (M + 1) / p = M / p := by rw [Nat.succ_div, if_neg h, add_zero]
      have ht : twoPart p (M + 1) = 2 := if_neg h
      rw [hdiv, ht, pow_succ, ← ih]
      ring

lemma sgn_mul_self (K m : ℕ) : sgn p K m * sgn p K m = 1 := by
  unfold sgn
  split_ifs <;> ring

lemma isUnit_sgnProd (K k : ℕ) : IsUnit (sgnProd p K k) := by
  have h : sgnProd p K k * sgnProd p K k = 1 := by
    unfold sgnProd
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => sgn_mul_self K (i + 1)
  exact ⟨⟨_, _, h, h⟩, rfl⟩

/-- `pf (2k)` by pairing `i` with `N - i`, `N = 2k+1`. -/
lemma pf_double_reflect (hp : p.Prime) (K : ℕ) {k : ℕ} (hdvd : p ∣ k + k + 1) :
    ((pf p (k + k) : ℕ) : ZMod (p ^ K)) =
      ((pf p k : ℕ) : ZMod (p ^ K)) * (sgnProd p K k * ((pf p k : ℕ) : ZMod (p ^ K)) *
        ∏ i ∈ range k, (1 + (-1) * ((k + k + 1 : ℕ) : ZMod (p ^ K)) * uinv p K (i + 1))) := by
  have hpt : ∀ i ∈ range k, ((unitPart p (k + k + 1 - (i + 1)) : ℕ) : ZMod (p ^ K)) =
      sgn p K (i + 1) * ((unitPart p (i + 1) : ℕ) : ZMod (p ^ K)) *
        (1 + (-1) * ((k + k + 1 : ℕ) : ZMod (p ^ K)) * uinv p K (i + 1)) := by
    intro i hi
    have := mem_range.1 hi
    exact cast_unitPart_sub hp K hdvd (by omega)
  have hsplit : pf p (k + k) = pf p k * ∏ i ∈ range k, unitPart p (k + k + 1 - (i + 1)) :=
    prod_range_split_reflect (fun m => unitPart p m) k
  rw [hsplit, Nat.cast_mul, Nat.cast_prod, prod_congr rfl hpt, prod_mul_distrib,
    prod_mul_distrib]
  unfold sgnProd pf
  simp only [Nat.cast_prod]

/-- `pf (2k)` by separating `2i` from `N - 2i`, `N = 2k+1`. -/
lemma pf_double_parity (hp : p.Prime) (hp5 : 5 ≤ p) (K : ℕ) {k : ℕ} (hdvd : p ∣ k + k + 1) :
    ((pf p (k + k) : ℕ) : ZMod (p ^ K)) =
      (((twoProd p k : ℕ) : ZMod (p ^ K)) * ((pf p k : ℕ) : ZMod (p ^ K))) *
        (sgnProd p K k * ((twoProd p k : ℕ) : ZMod (p ^ K)) * ((pf p k : ℕ) : ZMod (p ^ K)) *
          ∏ i ∈ range k,
            (1 + (-(uinv p K 2)) * ((k + k + 1 : ℕ) : ZMod (p ^ K)) * uinv p K (i + 1))) := by
  have hev : ∏ i ∈ range k, unitPart p (2 * (i + 1)) = twoProd p k * pf p k := by
    unfold twoProd pf
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => unitPart_two_mul hp hp5 (i + 1)
  have hpt : ∀ i ∈ range k, ((unitPart p (k + k + 1 - 2 * (i + 1)) : ℕ) : ZMod (p ^ K)) =
      sgn p K (i + 1) * ((twoPart p (i + 1) : ℕ) : ZMod (p ^ K)) *
        ((unitPart p (i + 1) : ℕ) : ZMod (p ^ K)) *
          (1 + (-(uinv p K 2)) * ((k + k + 1 : ℕ) : ZMod (p ^ K)) * uinv p K (i + 1)) := by
    intro i hi
    have := mem_range.1 hi
    exact cast_unitPart_sub_two hp hp5 K hdvd (by omega)
  have hsplit : pf p (k + k) = (∏ i ∈ range k, unitPart p (2 * (i + 1))) *
      ∏ i ∈ range k, unitPart p (k + k + 1 - 2 * (i + 1)) :=
    prod_range_even_odd (fun m => unitPart p m) k
  rw [hsplit, hev, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, prod_congr rfl hpt,
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  unfold sgnProd twoProd pf
  simp only [Nat.cast_prod]

/-- `∏ (1 - N/i) = twoProd² ∏ (1 - N/(2i))` over `i ≤ k`, `N = 2k+1`. -/
lemma two_power_rel (hp : p.Prime) (hp5 : 5 ≤ p) (K : ℕ) {k : ℕ} (hdvd : p ∣ k + k + 1) :
    ∏ i ∈ range k, (1 + (-1) * ((k + k + 1 : ℕ) : ZMod (p ^ K)) * uinv p K (i + 1)) =
      ((twoProd p k : ℕ) : ZMod (p ^ K)) ^ 2 *
        ∏ i ∈ range k,
          (1 + (-(uinv p K 2)) * ((k + k + 1 : ℕ) : ZMod (p ^ K)) * uinv p K (i + 1)) := by
  have w1 := pf_double_reflect hp K hdvd
  have w2 := pf_double_parity hp hp5 K hdvd
  have hu : IsUnit (((pf p k : ℕ) : ZMod (p ^ K)) ^ 2 * sgnProd p K k) :=
    ((isUnit_pf hp K k).pow 2).mul (isUnit_sgnProd K k)
  apply hu.mul_left_cancel
  linear_combination w2 - w1

/-- Everything needed about an odd index `N = 2k+1 = n p^r`, in one statement. -/
lemma odd_facts (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ} (hr : 0 < r) {k k' n : ℕ}
    (hN : 2 * k + 1 = n * p ^ r) (hNN : 2 * k + 1 = p * (2 * k' + 1)) (hkk : k' ≤ k) :
    ∃ Ψ E : ZMod (p ^ (3 * r)), IsUnit Ψ ∧ E * 2 ^ (4 * (k - k')) = 1 ∧
      ∀ j : ℕ, ((pf p (j * (2 * k + 1) + k) : ℕ) : ZMod (p ^ (3 * r))) =
        ((pf p (p ^ r) : ℕ) : ZMod (p ^ (3 * r))) ^ (j * n) * Ψ * E ^ j := by
  have h2k : 2 * k + 1 = k + k + 1 := by ring
  have hpN : p ∣ 2 * k + 1 := by rw [hNN]; exact dvd_mul_right p _
  have hdvd : p ∣ k + k + 1 := by rw [← h2k]; exact hpN
  have hx3 : ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) ^ 3 = 0 := by
    rw [hN, Nat.cast_mul]
    linear_combination ((n : ZMod (p ^ (3 * r))) ^ 3) * cast_pow_cube p r
  have hsq := sum_sq_uinv_half hp hp5 hr hN
  have h2u := isUnit_two hp hp5 (3 * r)
  have e2 := two_mul_uinv_two hp hp5 (3 * r)
  have hdiv : k / p = k' := by
    have e : 2 * k + 1 = 2 * (k' * p) + p := by rw [hNN]; ring
    have e' : (k' + 1) * p = k' * p + p := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hT : twoProd p k = 2 ^ (k - k') := by
    have h := twoProd_mul p k
    have e : (2 : ℕ) ^ k = 2 ^ (k - k') * 2 ^ k' := by
      rw [← pow_add]
      congr 1
      omega
    rw [hdiv, e] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  have hrel := two_power_rel hp hp5 (3 * r) hdvd
  rw [← h2k, hT] at hrel
  have hE : (∏ i ∈ range k,
      (1 + ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) * uinv p (3 * r) (i + 1))) *
        ((((2 : ℕ) ^ (k - k') : ℕ) : ZMod (p ^ (3 * r))) ^ 2) ^ 2 = 1 :=
    exp_two_power h2u (uinv p (3 * r) 2) e2 _ (fun i => uinv p (3 * r) (i + 1)) k hx3 hsq _ hrel
  refine ⟨((pf p k : ℕ) : ZMod (p ^ (3 * r))),
    ∏ i ∈ range k, (1 + ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) * uinv p (3 * r) (i + 1)),
    isUnit_pf hp (3 * r) k, ?_, ?_⟩
  · have he : (2 : ZMod (p ^ (3 * r))) ^ (4 * (k - k')) =
        ((((2 : ℕ) ^ (k - k') : ℕ) : ZMod (p ^ (3 * r))) ^ 2) ^ 2 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul, Nat.cast_ofNat]
      congr 1
      ring
    rw [he]
    exact hE
  · intro j
    have hjd : p ∣ j * (2 * k + 1) := Dvd.dvd.mul_left hpN j
    have hfull : ((pf p (j * (2 * k + 1)) : ℕ) : ZMod (p ^ (3 * r))) =
        ((pf p (p ^ r) : ℕ) : ZMod (p ^ (3 * r))) ^ (j * n) := by
      rw [← pf_block hp hp5 hr, hN, mul_assoc]
    have hpt : ∀ i ∈ range k,
        ((unitPart p (j * (2 * k + 1) + (i + 1)) : ℕ) : ZMod (p ^ (3 * r))) =
          ((unitPart p (i + 1) : ℕ) : ZMod (p ^ (3 * r))) *
            (1 + (j : ZMod (p ^ (3 * r))) * ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) *
              uinv p (3 * r) (i + 1)) := by
      intro i _
      rw [cast_unitPart_add hp (3 * r) hjd, Nat.cast_mul]
    have hpow : ∏ i ∈ range k,
        (1 + (j : ZMod (p ^ (3 * r))) * ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) *
          uinv p (3 * r) (i + 1)) =
        (∏ i ∈ range k,
          (1 + ((2 * k + 1 : ℕ) : ZMod (p ^ (3 * r))) * uinv p (3 * r) (i + 1))) ^ j :=
      prod_scale_pow h2u _ (fun i => uinv p (3 * r) (i + 1)) k hx3 hsq j
    have hΨ : ((pf p k : ℕ) : ZMod (p ^ (3 * r))) =
        ∏ i ∈ range k, ((unitPart p (i + 1) : ℕ) : ZMod (p ^ (3 * r))) := by
      unfold pf
      rw [Nat.cast_prod]
    rw [pf_add, Nat.cast_mul, hfull, Nat.cast_prod, prod_congr rfl hpt, prod_mul_distrib, hpow,
      hΨ]
    ring

/- ### Arithmetic helpers for integrality -/

lemma div_helper (e c b q N : ℕ) (he : 0 < e) (hN : N = e * c) :
    c * b / q = (N * b / q) / e := by
  subst hN
  rw [Nat.div_div_eq_div_mul, mul_comm q e, mul_assoc, Nat.mul_div_mul_left _ _ he]

/-- For odd `c = 2j+1`: `⌊(c b + j)/q⌋ = ⌊⌊L(2b+1)/q⌋ / e⌋` whenever `2L = e c`. -/
lemma half_floor (c j b q e L : ℕ) (hc : c = 2*j+1) (hL : 2*L = e*c) (he : 0 < e) :
    (c*b + j)/q = (L*(2*b+1)/q)/e := by
  have h1 : (c*b + j)/q = (c*(2*b+1))/(2*q) := by
    have hodd : c*(2*b+1) = 2*(c*b+j) + 1 := by subst hc; ring
    rw [hodd, ← Nat.div_div_eq_div_mul, show (2*(c*b+j)+1)/2 = c*b+j by omega]
  have h2 : (L*(2*b+1)/q)/e = (c*(2*b+1))/(2*q) := by
    rw [Nat.div_div_eq_div_mul]
    have e1 : 2*(L*(2*b+1)) = e*(c*(2*b+1)) := by
      calc 2*(L*(2*b+1)) = (2*L)*(2*b+1) := by ring
        _ = (e*c)*(2*b+1) := by rw [hL]
        _ = e*(c*(2*b+1)) := by ring
    have e2 : 2*(q*e) = e*(2*q) := by ring
    rw [← Nat.mul_div_mul_left (L*(2*b+1)) (q*e) (show 0 < 2 by norm_num), e1, e2,
      Nat.mul_div_mul_left _ _ he]
  rw [h1, h2]

lemma padic_fact (p : ℕ) [hp : Fact p.Prime] (M n : ℕ) (h : n ≤ M) :
    padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 (M+1), n / p^i :=
  padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_of_le h))

lemma pv_mul_fact (p : ℕ) [Fact p.Prime] (x n : ℕ) (hx : x ≠ 0) :
    padicValNat p (x * n.factorial) = padicValNat p x + padicValNat p n.factorial :=
  padicValNat.mul hx (Nat.factorial_ne_zero n)

/- ### Gamma at integers and half-integers -/

/-- `Γ(x) = m!` when `x = m + 1`. -/
lemma Gamma_eq_factorial {x : ℝ} (m : ℕ) (hx : x = (m : ℝ) + 1) :
    Real.Gamma x = (m.factorial : ℝ) := by
  subst hx
  exact Real.Gamma_nat_eq_factorial m

/-- Legendre duplication at a half-integer: `j! Γ(j + 3/2) 2^(2j+1) = (2j+1)! √π`. -/
lemma dup_half (j : ℕ) (c : ℝ) (hc : c = (j:ℝ) + 3/2) :
    (j.factorial : ℝ) * Real.Gamma c * (2:ℝ)^(2*j+1) = ((2*j+1).factorial : ℝ) * √Real.pi := by
  have h := Real.Gamma_mul_Gamma_add_half ((j:ℝ) + 1)
  have e1 : Real.Gamma ((j:ℝ) + 1) = (j.factorial : ℝ) := Real.Gamma_nat_eq_factorial j
  have e2 : Real.Gamma (2 * ((j:ℝ) + 1)) = ((2*j+1).factorial : ℝ) :=
    Gamma_eq_factorial (2*j+1) (by push_cast; ring)
  have e3 : (2:ℝ) ^ (1 - 2 * ((j:ℝ) + 1)) * (2:ℝ) ^ (2*j+1) = 1 := by
    have hsum : (1 - 2 * ((j:ℝ) + 1)) + ((2*j+1 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [← Real.rpow_natCast (2:ℝ) (2*j+1), ← Real.rpow_add (by norm_num : (0:ℝ) < 2), hsum,
      Real.rpow_zero]
  have e4 : (j:ℝ) + 1 + 1/2 = c := by rw [hc]; ring
  rw [e1, e2, e4] at h
  linear_combination (2:ℝ)^(2*j+1) * h + (((2*j+1).factorial : ℝ) * √Real.pi) * e3

/- ### The general congruence for lists of slopes

Everything from here on is stated for arbitrary lists, so one proof covers every balanced
factorial ratio at once. -/

/-- The integer slope seen at an odd index: `c/2` if `c` is even, `c` if `c` is odd. -/
def tau (c : ℕ) : ℕ := if c % 2 = 0 then c / 2 else c

lemma sum_map_mul (l : List ℕ) (M : ℕ) : (l.map fun c => c * M).sum = l.sum * M := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_mul_add (l : List ℕ) (M k : ℕ) :
    (l.map fun j => j * M + k).sum = l.sum * M + l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

lemma prod_fact_ne_zero (l : List ℕ) : (l.map Nat.factorial).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Nat.factorial_ne_zero a) ih

/-- `∏ a! = p^(Σ ⌊a/p⌋) · ∏ ⌊a/p⌋! · ∏ pf(a)` over a list of arguments. -/
lemma fact_list (p : ℕ) (as : List ℕ) :
    (as.map Nat.factorial).prod =
      p^((as.map (· / p)).sum) * ((as.map (· / p)).map Nat.factorial).prod *
        ((as.map (pf p)).prod) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, fact_split p a, pow_add]
    ring

/-- One step down: divide every argument by `p`. -/
lemma step_int (hp : p.Prime) (nl dl : List ℕ) (a b a' b' m m' : ℕ)
    (hq : (nl.map (· / p)).sum = (dl.map (· / p)).sum)
    (hm : m * (dl.map Nat.factorial).prod * 2^a = (nl.map Nat.factorial).prod * 2^b)
    (hm' : m' * ((dl.map (· / p)).map Nat.factorial).prod * 2^a' =
      ((nl.map (· / p)).map Nat.factorial).prod * 2^b') :
    (m : ℤ) * (((dl.map (pf p)).prod : ℕ) : ℤ) * 2^(a + b') =
      (m' : ℤ) * (((nl.map (pf p)).prod : ℕ) : ℤ) * 2^(b + a') := by
  rw [fact_list p dl, fact_list p nl, hq] at hm
  have hD'ne := prod_fact_ne_zero (dl.map (· / p))
  set Q := (dl.map (· / p)).sum
  set D' := ((dl.map (· / p)).map Nat.factorial).prod
  set N' := ((nl.map (· / p)).map Nat.factorial).prod
  set FD := (dl.map (pf p)).prod
  set FN := (nl.map (pf p)).prod
  have hmz : (m:ℤ) * ((p:ℤ)^Q * (D':ℤ) * (FD:ℤ)) * 2^a = ((p:ℤ)^Q * (N':ℤ) * (FN:ℤ)) * 2^b := by
    exact_mod_cast hm
  have hmz' : (m':ℤ) * (D':ℤ) * 2^a' = (N':ℤ) * 2^b' := by exact_mod_cast hm'
  have hne : ((p:ℤ)^Q * (D':ℤ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero Q (Nat.cast_ne_zero.2 hp.ne_zero)) (Nat.cast_ne_zero.2 hD'ne)
  apply mul_left_cancel₀ hne
  linear_combination (2:ℤ)^b' * hmz - ((p:ℤ)^Q * (FN:ℤ) * 2^b) * hmz'

lemma cast_pf_full (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ} (hr : 0 < r) {n N : ℕ} (hN : N = n * p^r)
    (l : List ℕ) :
    (((l.map fun c => pf p (c * N)).prod : ℕ) : ZMod (p^(3*r))) =
      ((pf p (p^r) : ℕ) : ZMod (p^(3*r)))^(l.sum * n) := by
  subst hN
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    rw [ih, add_mul, pow_add]
    congr 1
    rw [← mul_assoc, pf_block hp hp5 hr]

lemma cast_pf_half {R : Type*} [CommRing R] (Φ Ψ E : R) (n N k : ℕ)
    (hF : ∀ j : ℕ, ((pf p (j*N + k) : ℕ) : R) = Φ^(j*n) * Ψ * E^j) (l : List ℕ) :
    (((l.map fun j => pf p (j * N + k)).prod : ℕ) : R) =
      Φ^(l.sum * n) * Ψ^l.length * E^l.sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_mul]
    rw [ih, hF j]
    ring

/-- `p^r = p · p^(r-1)` for `r ≥ 1`. -/
lemma pow_pred_mul (p : ℕ) {r : ℕ} (hr : 0 < r) : p ^ r = p * p ^ (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ']

/-- One level down at an odd index: with `2k+1 = n p^r` and `2k'+1 = n p^(r-1)` one has
`2k+1 = p (2k'+1)`, `k' ≤ k`, and `k = p k' + t` for some `t < p`. -/
lemma odd_index_down (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ} (hr : 0 < r) {k k' n : ℕ}
    (hN : 2*k+1 = n*p^r) (hN' : 2*k'+1 = n*p^(r-1)) :
    2*k+1 = p*(2*k'+1) ∧ k' ≤ k ∧ ∃ t, t < p ∧ k = p*k' + t := by
  have hNN : 2*k+1 = p*(2*k'+1) := by
    rw [hN, hN', pow_pred_mul p hr]
    ring
  have hexp : p*(2*k'+1) = 2*(p*k') + p := by ring
  have hpk : k' ≤ p*k' := Nat.le_mul_of_pos_left k' hp.pos
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  exact ⟨hNN, by omega, (p - 1) / 2, by omega, by omega⟩

/-- The last step of the odd case, in any commutative ring: if `E c^w = 1` and the exponents
balance, the common unit factor cancels. -/
lemma cancel_with_inverse {R : Type*} [CommRing R] {x y Φ Ψ E c : R}
    {w A₁ A₂ B₁ B₂ L e₁ e₂ a b : ℕ}
    (hΦ : IsUnit Φ) (hΨ : IsUnit Ψ) (hc : IsUnit c) (hE : E * c ^ w = 1)
    (hAB : B₁ + B₂ = A₁ + A₂) (hexp : w * e₂ + a = w * e₁ + b)
    (h : x * (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L * E ^ e₁) * c ^ a =
      y * (Φ ^ B₁ * Φ ^ B₂ * Ψ ^ L * E ^ e₂) * c ^ b) :
    x = y := by
  have h1 : E ^ e₁ * c ^ (w * e₁) = 1 := by rw [pow_mul, ← mul_pow, hE, one_pow]
  have h2 : E ^ e₂ * c ^ (w * e₂) = 1 := by rw [pow_mul, ← mul_pow, hE, one_pow]
  have hΦeq : Φ ^ B₁ * Φ ^ B₂ = Φ ^ A₁ * Φ ^ A₂ := by rw [← pow_add, ← pow_add, hAB]
  have ea : c ^ (w * e₂ + a) = c ^ (w * e₂) * c ^ a := pow_add _ _ _
  have eb : c ^ (w * e₂ + a) = c ^ (w * e₁) * c ^ b := by rw [hexp, pow_add]
  have hU : IsUnit (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L * c ^ (w * e₂ + a)) :=
    (((hΦ.pow A₁).mul (hΦ.pow A₂)).mul (hΨ.pow L)).mul (hc.pow _)
  apply hU.mul_right_cancel
  calc x * (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L * c ^ (w * e₂ + a))
      = x * (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L * (c ^ (w * e₂) * c ^ a)) := by rw [ea]
    _ = y * (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L * (c ^ (w * e₁) * c ^ b)) := by
        linear_combination (c ^ (w * e₁) * c ^ (w * e₂)) * h
          - (x * (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L) * c ^ a * c ^ (w * e₂)) * h1
          + (y * (Φ ^ B₁ * Φ ^ B₂ * Ψ ^ L) * c ^ b * c ^ (w * e₁)) * h2
          + (y * Ψ ^ L * c ^ (w * e₁) * c ^ b) * hΦeq
    _ = y * (Φ ^ A₁ * Φ ^ A₂ * Ψ ^ L * c ^ (w * e₂ + a)) := by rw [eb]

/-- Balanced factorial ratios at integer index: the `p^(3r)` congruence. -/
theorem even_general (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ} (hr : 0 < r) (n' : ℕ)
    (fn fd : List ℕ) (hbal : fn.sum = fd.sum) (m m' : ℕ)
    (hm : m * ((fd.map fun c => c * (n' * p^r)).map Nat.factorial).prod =
      ((fn.map fun c => c * (n' * p^r)).map Nat.factorial).prod)
    (hm' : m' * ((fd.map fun c => c * (n' * p^(r-1))).map Nat.factorial).prod =
      ((fn.map fun c => c * (n' * p^(r-1))).map Nat.factorial).prod) :
    (m : ZMod (p^(3*r))) = m' := by
  have hM : n' * p^r = p * (n' * p^(r-1)) := by rw [pow_pred_mul p hr]; ring
  have hquot : ∀ l : List ℕ, (l.map fun c => c * (n' * p^r)).map (· / p) =
      l.map fun c => c * (n' * p^(r-1)) := by
    intro l
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    show c * (n' * p^r) / p = c * (n' * p^(r-1))
    rw [hM, show c * (p * (n' * p^(r-1))) = p * (c * (n' * p^(r-1))) by ring,
      Nat.mul_div_cancel_left _ hp.pos]
  have hq : ((fn.map fun c => c * (n' * p^r)).map (· / p)).sum =
      ((fd.map fun c => c * (n' * p^r)).map (· / p)).sum := by
    rw [hquot, hquot, sum_map_mul, sum_map_mul, hbal]
  have hstep := step_int hp (fn.map fun c => c * (n' * p^r)) (fd.map fun c => c * (n' * p^r))
    0 0 0 0 m m' hq (by rw [pow_zero, mul_one, mul_one]; exact hm)
    (by rw [hquot, hquot, pow_zero, mul_one, mul_one]; exact hm')
  have hR := congrArg (Int.cast : ℤ → ZMod (p^(3*r))) hstep
  simp only [add_zero, pow_zero, mul_one, Int.cast_mul, Int.cast_natCast] at hR
  have hmap : ∀ l : List ℕ, (l.map fun c => c * (n' * p^r)).map (pf p) =
      l.map fun c => pf p (c * (n' * p^r)) := by
    intro l; rw [List.map_map]; rfl
  rw [hmap, hmap, cast_pf_full hp hp5 hr rfl, cast_pf_full hp hp5 hr rfl, hbal] at hR
  exact ((isUnit_pf hp (3*r) (p^r)).pow _).mul_right_cancel hR

/-- Half-index factorial ratios at odd index: the `p^(3r)` congruence. Numerator arguments
are `c N` (`c ∈ fn`) and `j N + k` (`j ∈ hn`), denominator arguments likewise, `N = 2k+1`. -/
theorem odd_general (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ} (hr : 0 < r) {k k' n : ℕ}
    (hN : 2*k+1 = n*p^r) (hN' : 2*k'+1 = n*p^(r-1))
    (fn fd hn hd : List ℕ) (α β : ℕ)
    (hbal : fn.sum + hn.sum = fd.sum + hd.sum) (hlen : hn.length = hd.length)
    (h2 : β + 2 * hd.sum = α + 2 * hn.sum) (m m' : ℕ)
    (hm : m * (((fd.map fun c => c * (2*k+1)) ++ (hd.map fun j => j * (2*k+1) + k)).map
        Nat.factorial).prod * 2^(α * (2*k+1)) =
      (((fn.map fun c => c * (2*k+1)) ++ (hn.map fun j => j * (2*k+1) + k)).map
        Nat.factorial).prod * 2^(β * (2*k+1)))
    (hm' : m' * (((fd.map fun c => c * (2*k'+1)) ++ (hd.map fun j => j * (2*k'+1) + k')).map
        Nat.factorial).prod * 2^(α * (2*k'+1)) =
      (((fn.map fun c => c * (2*k'+1)) ++ (hn.map fun j => j * (2*k'+1) + k')).map
        Nat.factorial).prod * 2^(β * (2*k'+1))) :
    (m : ZMod (p^(3*r))) = m' := by
  obtain ⟨hNN, hkk, t, htp, hkt⟩ := odd_index_down hp hp5 hr hN hN'
  -- dividing the arguments by `p` gives the arguments one level down
  have hqf : ∀ l : List ℕ, (l.map fun c => c * (2*k+1)).map (· / p) =
      l.map fun c => c * (2*k'+1) := by
    intro l
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    show c * (2*k+1) / p = c * (2*k'+1)
    rw [hNN, show c * (p * (2*k'+1)) = p * (c * (2*k'+1)) by ring,
      Nat.mul_div_cancel_left _ hp.pos]
  have hqh : ∀ l : List ℕ, (l.map fun j => j * (2*k+1) + k).map (· / p) =
      l.map fun j => j * (2*k'+1) + k' := by
    intro l
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    show (j * (2*k+1) + k) / p = j * (2*k'+1) + k'
    have e : j * (2*k+1) + k = t + p * (j * (2*k'+1) + k') := by
      rw [hNN, hkt]
      ring
    rw [e, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt htp, zero_add]
  have hq : (((fn.map fun c => c * (2*k+1)) ++ (hn.map fun j => j * (2*k+1) + k)).map
        (· / p)).sum =
      (((fd.map fun c => c * (2*k+1)) ++ (hd.map fun j => j * (2*k+1) + k)).map (· / p)).sum := by
    rw [List.map_append, List.map_append, hqf, hqf, hqh, hqh, List.sum_append, List.sum_append,
      sum_map_mul, sum_map_mul, sum_map_mul_add, sum_map_mul_add, hlen]
    have e1 : fn.sum * (2*k'+1) + hn.sum * (2*k'+1) = fd.sum * (2*k'+1) + hd.sum * (2*k'+1) := by
      rw [← add_mul, ← add_mul, hbal]
    linarith
  have hm'' : m' * ((((fd.map fun c => c * (2*k+1)) ++ (hd.map fun j => j * (2*k+1) + k)).map
        (· / p)).map Nat.factorial).prod * 2^(α * (2*k'+1)) =
      ((((fn.map fun c => c * (2*k+1)) ++ (hn.map fun j => j * (2*k+1) + k)).map
        (· / p)).map Nat.factorial).prod * 2^(β * (2*k'+1)) := by
    have hl : ∀ a b : List ℕ,
        ((a.map fun c => c * (2*k+1)) ++ (b.map fun j => j * (2*k+1) + k)).map (· / p) =
          (a.map fun c => c * (2*k'+1)) ++ (b.map fun j => j * (2*k'+1) + k') := by
      intro a b; rw [List.map_append, hqf, hqh]
    rw [hl, hl]
    exact hm'
  have hstep := step_int hp _ _ _ _ _ _ m m' hq hm hm''
  have hcast := congrArg (Int.cast : ℤ → ZMod (p^(3*r))) hstep
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at hcast
  -- evaluate the products of `pf`
  obtain ⟨Ψ, E, hΨ, hEQ, hF⟩ := odd_facts hp hp5 hr hN hNN hkk
  have hmapf : ∀ l : List ℕ, (l.map fun c => c * (2*k+1)).map (pf p) =
      l.map fun c => pf p (c * (2*k+1)) := by
    intro l; rw [List.map_map]; rfl
  have hmaph : ∀ l : List ℕ, (l.map fun j => j * (2*k+1) + k).map (pf p) =
      l.map fun j => pf p (j * (2*k+1) + k) := by
    intro l; rw [List.map_map]; rfl
  have hfull : ∀ l : List ℕ,
      (((l.map fun c => pf p (c * (2*k+1))).prod : ℕ) : ZMod (p^(3*r))) =
        ((pf p (p^r) : ℕ) : ZMod (p^(3*r)))^(l.sum * n) :=
    fun l => cast_pf_full hp hp5 hr hN l
  have hhalf : ∀ l : List ℕ,
      (((l.map fun j => pf p (j * (2*k+1) + k)).prod : ℕ) : ZMod (p^(3*r))) =
        ((pf p (p^r) : ℕ) : ZMod (p^(3*r)))^(l.sum * n) * Ψ^l.length * E^l.sum :=
    fun l => cast_pf_half _ Ψ E n (2*k+1) k hF l
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hmapf, hmapf,
    hmaph, hmaph] at hcast
  simp only [Nat.cast_mul] at hcast
  rw [hfull, hfull, hhalf, hhalf, hlen] at hcast
  -- balance the exponents and cancel the common unit
  have hAB : fn.sum * n + hn.sum * n = fd.sum * n + hd.sum * n := by
    rw [← add_mul, ← add_mul, hbal]
  have hexp : 4*(k-k') * hn.sum + (α * (2*k+1) + β * (2*k'+1)) =
      4*(k-k') * hd.sum + (β * (2*k+1) + α * (2*k'+1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
    rw [Nat.add_sub_cancel_left]
    have := congrArg (fun z => 2*d*z) h2
    simp only at this
    ring_nf at this ⊢
    linarith
  refine cancel_with_inverse (L := hd.length) (isUnit_pf hp (3*r) (p^r)) hΨ
    (isUnit_two hp hp5 (3*r)) hEQ hAB hexp ?_
  linear_combination hcast

/- ### From Gamma quotients to factorials, for lists -/

lemma gamma_even_index (c M : ℕ) :
    Real.Gamma ((c:ℝ) * ((2*M : ℕ) : ℝ) / 2 + 1) = (((c * M).factorial : ℕ) : ℝ) :=
  Gamma_eq_factorial _ (by push_cast; ring)

lemma gamma_list_even (l : List ℕ) (M : ℕ) :
    (l.map fun c : ℕ => Real.Gamma ((c:ℝ) * ((2*M : ℕ) : ℝ) / 2 + 1)).prod =
      ((((l.map fun c => c * M).map Nat.factorial).prod : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, gamma_even_index, Nat.cast_mul]

lemma gamma_odd_even_slope (c k : ℕ) (hc : c % 2 = 0) :
    Real.Gamma ((c:ℝ) * ((2*k+1 : ℕ) : ℝ) / 2 + 1) = (((tau c * (2*k+1)).factorial : ℕ) : ℝ) := by
  have ht : tau c = c / 2 := by simp [tau, hc]
  rw [ht]
  refine Gamma_eq_factorial _ ?_
  have hc2 : (c:ℝ) = 2 * ((c / 2 : ℕ) : ℝ) := by
    have : c = 2 * (c / 2) := by omega
    exact_mod_cast this
  rw [hc2]; push_cast; ring

/-- Duplication formula for an odd slope `c` at the odd index `2k+1`. -/
lemma gamma_odd_odd_slope (c k : ℕ) (hc : c % 2 = 1) :
    Real.Gamma ((c:ℝ) * ((2*k+1 : ℕ) : ℝ) / 2 + 1) * (2:ℝ)^(c * (2*k+1)) *
        (((c / 2 * (2*k+1) + k).factorial : ℕ) : ℝ) =
      (((c * (2*k+1)).factorial : ℕ) : ℝ) * √Real.pi := by
  have hcn : c = 2 * (c / 2) + 1 := by omega
  have h := dup_half (c / 2 * (2*k+1) + k) ((c:ℝ) * ((2*k+1 : ℕ) : ℝ) / 2 + 1) (by
    have hc2 : (c:ℝ) = 2 * ((c / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcn
    rw [hc2]; push_cast; ring)
  have harg : 2 * (c / 2 * (2*k+1) + k) + 1 = c * (2*k+1) := by
    generalize c / 2 = j at hcn ⊢
    subst hcn; ring
  rw [harg] at h
  linear_combination h

lemma gamma_list_odd (l : List ℕ) (k : ℕ) :
    (l.map fun c : ℕ => Real.Gamma ((c:ℝ) * ((2*k+1 : ℕ) : ℝ) / 2 + 1)).prod *
        (2:ℝ)^((l.filter fun c => c % 2 = 1).sum * (2*k+1)) *
        ((((((l.filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*k+1) + k).map Nat.factorial).prod : ℕ) : ℝ) =
      (((((l.map tau).map fun c => c * (2*k+1)).map Nat.factorial).prod : ℕ) : ℝ) *
        (√Real.pi)^((l.filter fun c => c % 2 = 1).length) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases hc : c % 2 = 1
    · have hf : (c :: l).filter (fun c => c % 2 = 1) = c :: l.filter (fun c => c % 2 = 1) := by
        simp [hc]
      rw [hf]
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_mul]
      have ht : tau c = c := by simp [tau, hc]
      rw [ht]
      have h := gamma_odd_odd_slope c k hc
      have key := congrArg₂ (· * ·) h ih
      simp only at key
      linear_combination key
    · have hc0 : c % 2 = 0 := by omega
      have hf : (c :: l).filter (fun c => c % 2 = 1) = l.filter (fun c => c % 2 = 1) := by
        simp [hc]
      rw [hf]
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [gamma_odd_even_slope c k hc0]
      linear_combination (((tau c * (2*k+1)).factorial : ℕ) : ℝ) * ih

/-- At an even index the half-index value is an ordinary factorial ratio. -/
lemma halfIndex_even_rel (u v : List ℕ) (M m : ℕ) (h : halfIndex u v (2*M) = (m : ℝ)) :
    m * ((v.map fun c => c * M).map Nat.factorial).prod =
      ((u.map fun c => c * M).map Nat.factorial).prod := by
  unfold halfIndex at h
  rw [gamma_list_even, gamma_list_even] at h
  have hpos : ((((v.map fun c => c * M).map Nat.factorial).prod : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast prod_fact_ne_zero _
  rw [div_eq_iff hpos] at h
  exact_mod_cast h.symm

lemma odd_rel_algebra {PU PV BU BV TU TV S a b m : ℝ} (hS : S ≠ 0) (hPV : PV ≠ 0)
    (h : PU / PV = m) (hu : PU * a * BU = TU * S) (hv : PV * b * BV = TV * S) :
    m * (TV * BU) * a = (TU * BV) * b := by
  rw [div_eq_iff hPV] at h
  apply mul_left_cancel₀ hS
  linear_combination (b * BV) * hu - (m * a * BU) * hv - (a * BU * b * BV) * h

/-- At an odd index `2k+1` the half-index value satisfies an exact relation between
factorials, with an explicit power of two on each side. -/
lemma halfIndex_odd_rel (u v : List ℕ)
    (hpar : (u.filter fun c => c % 2 = 1).length = (v.filter fun c => c % 2 = 1).length)
    (k m : ℕ) (h : halfIndex u v (2*k+1) = (m : ℝ)) :
    m * ((((v.map tau).map fun c => c * (2*k+1)) ++
          (((u.filter fun c => c % 2 = 1).map fun c => c / 2).map
            fun j => j * (2*k+1) + k)).map Nat.factorial).prod *
        2^((u.filter fun c => c % 2 = 1).sum * (2*k+1)) =
      ((((u.map tau).map fun c => c * (2*k+1)) ++
          (((v.filter fun c => c % 2 = 1).map fun c => c / 2).map
            fun j => j * (2*k+1) + k)).map Nat.factorial).prod *
        2^((v.filter fun c => c % 2 = 1).sum * (2*k+1)) := by
  unfold halfIndex at h
  have hu := gamma_list_odd u k
  have hv := gamma_list_odd v k
  rw [hpar] at hu
  have hS : (√Real.pi)^((v.filter fun c => c % 2 = 1).length) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hPV : (v.map fun c : ℕ => Real.Gamma ((c:ℝ) * ((2*k+1 : ℕ) : ℝ) / 2 + 1)).prod ≠ 0 := by
    apply List.prod_ne_zero
    simp only [List.mem_map, not_exists, not_and]
    intro c _ hc
    exact (Real.Gamma_pos_of_pos (by positivity)).ne' hc
  have key := odd_rel_algebra hS hPV h hu hv
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append]
  exact_mod_cast key

lemma odd_sum_eq (l : List ℕ) :
    (l.filter fun c => c % 2 = 1).sum =
      2 * ((l.filter fun c => c % 2 = 1).map fun c => c / 2).sum +
        (l.filter fun c => c % 2 = 1).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases hc : c % 2 = 1
    · rw [show (c :: l).filter (fun c => c % 2 = 1) = c :: l.filter (fun c => c % 2 = 1) by
        simp [hc]]
      simp only [List.sum_cons, List.map_cons, List.length_cons]
      omega
    · rw [show (c :: l).filter (fun c => c % 2 = 1) = l.filter (fun c => c % 2 = 1) by
        simp [hc]]
      exact ih

lemma two_tau_sum (l : List ℕ) :
    2 * (l.map tau).sum = l.sum + (l.filter fun c => c % 2 = 1).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases hc : c % 2 = 1
    · rw [show (c :: l).filter (fun c => c % 2 = 1) = c :: l.filter (fun c => c % 2 = 1) by
        simp [hc]]
      have ht : tau c = c := by simp [tau, hc]
      simp only [List.sum_cons, List.map_cons, ht]
      omega
    · rw [show (c :: l).filter (fun c => c % 2 = 1) = l.filter (fun c => c % 2 = 1) by
        simp [hc]]
      have ht : tau c = c / 2 := by
        have : c % 2 = 0 := by omega
        simp [tau, this]
      simp only [List.sum_cons, List.map_cons, ht]
      omega


/- ### Integrality: a finite criterion for lists of slopes

Legendre's formula turns divisibility of products of factorials into inequalities between
sums of floors, one for each `q ≥ 1`. For the arguments that occur here every floor is
`⌊K/e⌋` for one number `K` below `L` (even index) or `2L` (odd index), where every slope
divides `L`; so finitely many inequalities suffice. -/

lemma mem_le_sum (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

lemma padic_list (q : ℕ) [Fact q.Prime] (B : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a ≤ B) :
    padicValNat q (l.map Nat.factorial).prod =
      ∑ i ∈ Finset.Ico 1 (B+1), (l.map (· / q^i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValNat.mul (Nat.factorial_ne_zero a) (prod_fact_ne_zero l),
      padic_fact q B a (hl a (by simp)), ih (fun x hx => hl x (by simp [hx])),
      Finset.sum_add_distrib]

/-- Divisibility of products of factorials from inequalities between sums of floors. -/
lemma dvd_of_floors (dl nl : List ℕ)
    (h : ∀ q : ℕ, 0 < q → (dl.map (· / q)).sum ≤ (nl.map (· / q)).sum) :
    (dl.map Nat.factorial).prod ∣ (nl.map Nat.factorial).prod := by
  refine (Nat.factorization_prime_le_iff_dvd (prod_fact_ne_zero dl) (prod_fact_ne_zero nl)).1 ?_
  intro q hq
  haveI : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq,
    padic_list q (dl.sum + nl.sum) dl (fun a ha => by have := mem_le_sum dl a ha; omega),
    padic_list q (dl.sum + nl.sum) nl (fun a ha => by have := mem_le_sum nl a ha; omega)]
  exact Finset.sum_le_sum (fun i _ => h (q^i) (pow_pos hq.pos i))

lemma even_floor_list (l : List ℕ) (L w b q : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hl : ∀ c ∈ l, 0 < c ∧ c ∣ L) :
    ((l.map fun c => c * (q*w+b)).map (· / q)).sum =
      l.sum * w + (l.map fun c => (L*b/q) / (L/c)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun x hx => hl x (by simp [hx]))]
    have e1 : c * (q*w+b) / q = c * w + c * b / q := by
      rw [show c * (q*w+b) = q*(c*w) + c*b by ring, Nat.mul_add_div hq]
    have e2 : c * b / q = (L*b/q) / (L/c) :=
      div_helper (L/c) c b q L (Nat.div_pos (Nat.le_of_dvd hL hc.2) hc.1)
        (Nat.div_mul_cancel hc.2).symm
    rw [e1, e2]; ring

lemma tau_pos_dvd (c L : ℕ) (hc : 0 < c ∧ c ∣ L) : 0 < tau c ∧ tau c ∣ L := by
  unfold tau
  split_ifs with h
  · refine ⟨by omega, Dvd.dvd.trans ⟨2, by omega⟩ hc.2⟩
  · exact hc

lemma top_floor_list (l : List ℕ) (L w b q : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hl : ∀ c ∈ l, 0 < c ∧ c ∣ L) :
    (((l.map tau).map fun c => c * (2*(q*w+b)+1)).map (· / q)).sum =
      2 * (l.map tau).sum * w + (l.map fun c => (L*(2*b+1)/q) / (L / tau c)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have ht := tau_pos_dvd c L (hl c (by simp))
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun x hx => hl x (by simp [hx]))]
    have e1 : tau c * (2*(q*w+b)+1) / q = 2 * tau c * w + tau c * (2*b+1) / q := by
      rw [show tau c * (2*(q*w+b)+1) = q*(2 * tau c * w) + tau c * (2*b+1) by ring,
        Nat.mul_add_div hq]
    have e2 : tau c * (2*b+1) / q = (L*(2*b+1)/q) / (L / tau c) :=
      div_helper (L / tau c) (tau c) (2*b+1) q L (Nat.div_pos (Nat.le_of_dvd hL ht.2) ht.1)
        (Nat.div_mul_cancel ht.2).symm
    rw [e1, e2]; ring

lemma bot_floor_list (lo : List ℕ) (L w b q : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hl : ∀ c ∈ lo, c % 2 = 1 ∧ c ∣ L) :
    (((lo.map fun c => c / 2).map fun j => j * (2*(q*w+b)+1) + (q*w+b)).map (· / q)).sum =
      lo.sum * w + (lo.map fun c => (L*(2*b+1)/q) / (2 * L / c)).sum := by
  induction lo with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun x hx => hl x (by simp [hx]))]
    have hcn : c = 2 * (c / 2) + 1 := by omega
    have hcL : c ≤ L := Nat.le_of_dvd hL hc.2
    have e2 : (c * b + c / 2) / q = (L*(2*b+1)/q) / (2 * L / c) :=
      half_floor c (c / 2) b q (2 * L / c) L hcn
        (Nat.div_mul_cancel (Dvd.dvd.mul_left hc.2 2)).symm
        (Nat.div_pos (by omega) (by omega))
    have e1 : (c / 2 * (2*(q*w+b)+1) + (q*w+b)) / q = c * w + (c * b + c / 2) / q := by
      have e0 : c / 2 * (2*(q*w+b)+1) + (q*w+b) = q * (c * w) + (c * b + c / 2) := by
        generalize c / 2 = j at hcn ⊢
        subst hcn; ring
      rw [e0, Nat.mul_add_div hq]
    rw [e1, e2]; ring

lemma even_dvd_list (u v : List ℕ) (hbal : u.sum = v.sum) (L : ℕ) (hL : 0 < L)
    (hu : ∀ c ∈ u, 0 < c ∧ c ∣ L) (hv : ∀ c ∈ v, 0 < c ∧ c ∣ L)
    (heven : ∀ K < L, (v.map fun c => K / (L / c)).sum ≤ (u.map fun c => K / (L / c)).sum)
    (M : ℕ) :
    ((v.map fun c => c * M).map Nat.factorial).prod ∣
      ((u.map fun c => c * M).map Nat.factorial).prod := by
  apply dvd_of_floors
  intro q hq
  obtain ⟨w, b, hb, rfl⟩ : ∃ w b, b < q ∧ M = q*w + b :=
    ⟨M/q, M%q, Nat.mod_lt _ hq, (Nat.div_add_mod M q).symm⟩
  rw [even_floor_list v L w b q hq hL hv, even_floor_list u L w b q hq hL hu, hbal]
  have hK : L*b/q < L := by
    rw [Nat.div_lt_iff_lt_mul hq]; nlinarith
  have := heven _ hK
  omega

lemma odd_dvd_list (u v : List ℕ) (hbal : u.sum = v.sum) (L : ℕ) (hL : 0 < L)
    (hu : ∀ c ∈ u, 0 < c ∧ c ∣ L) (hv : ∀ c ∈ v, 0 < c ∧ c ∣ L)
    (hodd : ∀ K < 2 * L,
      (v.map fun c => K / (L / tau c)).sum +
          ((u.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum ≤
        (u.map fun c => K / (L / tau c)).sum +
          ((v.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum)
    (k : ℕ) :
    ((((v.map tau).map fun c => c * (2*k+1)) ++
        (((u.filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*k+1) + k)).map Nat.factorial).prod ∣
      ((((u.map tau).map fun c => c * (2*k+1)) ++
        (((v.filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*k+1) + k)).map Nat.factorial).prod := by
  apply dvd_of_floors
  intro q hq
  obtain ⟨w, b, hb, rfl⟩ : ∃ w b, b < q ∧ k = q*w + b :=
    ⟨k/q, k%q, Nat.mod_lt _ hq, (Nat.div_add_mod k q).symm⟩
  have hfu : ∀ c ∈ u.filter (fun c => c % 2 = 1), c % 2 = 1 ∧ c ∣ L := by
    intro c hc
    rw [List.mem_filter] at hc
    exact ⟨by simpa using hc.2, (hu c hc.1).2⟩
  have hfv : ∀ c ∈ v.filter (fun c => c % 2 = 1), c % 2 = 1 ∧ c ∣ L := by
    intro c hc
    rw [List.mem_filter] at hc
    exact ⟨by simpa using hc.2, (hv c hc.1).2⟩
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
    top_floor_list v L w b q hq hL hv, top_floor_list u L w b q hq hL hu,
    bot_floor_list _ L w b q hq hL hfu, bot_floor_list _ L w b q hq hL hfv]
  have hK : L*(2*b+1)/q < 2*L := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have : 2*b+1 < 2*q := by omega
    nlinarith
  have := hodd _ hK
  have S2u := two_tau_sum u
  have S2v := two_tau_sum v
  have hlin : 2 * (v.map tau).sum * w + (u.filter fun c => c % 2 = 1).sum * w =
      2 * (u.map tau).sum * w + (v.filter fun c => c % 2 = 1).sum * w := by
    rw [← add_mul, ← add_mul]; congr 1; omega
  omega

lemma gamma_list_ne_zero (l : List ℕ) (N : ℕ) :
    (l.map fun c : ℕ => Real.Gamma ((c:ℝ) * (N : ℝ) / 2 + 1)).prod ≠ 0 := by
  apply List.prod_ne_zero
  simp only [List.mem_map, not_exists, not_and]
  intro c _ hc
  exact (Real.Gamma_pos_of_pos (by positivity)).ne' hc

lemma odd_int_algebra {PU PV BU BV TU TV S a b t c0 : ℝ} (hPV : PV ≠ 0) (ha : a ≠ 0)
    (hb' : b ≠ 0) (hBU : BU ≠ 0) (hBV : BV ≠ 0)
    (hu : PU * a * BU = TU * S) (hv : PV * b * BV = TV * S) (hd : TU * BV = TV * BU * c0)
    (hab : b = a * t) :
    PU / PV = t * c0 := by
  rw [div_eq_iff hPV]
  have hne : a * BU * b * BV ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hBU) hb') hBV
  apply mul_right_cancel₀ hne
  linear_combination (b * BV) * hu - (t * c0 * a * BU) * hv + (S * b) * hd
    + (S * TV * BU * c0) * hab

lemma integral_core (u v : List ℕ) (L : ℕ) (hbal : u.sum = v.sum)
    (hpar : (u.filter fun c => c % 2 = 1).length = (v.filter fun c => c % 2 = 1).length)
    (hL : 0 < L) (hu : ∀ c ∈ u, 0 < c ∧ c ∣ L) (hv : ∀ c ∈ v, 0 < c ∧ c ∣ L)
    (h2 : (u.filter fun c => c % 2 = 1).sum ≤ (v.filter fun c => c % 2 = 1).sum)
    (heven : ∀ K < L, (v.map fun c => K / (L / c)).sum ≤ (u.map fun c => K / (L / c)).sum)
    (hodd : ∀ K < 2 * L,
      (v.map fun c => K / (L / tau c)).sum +
          ((u.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum ≤
        (u.map fun c => K / (L / tau c)).sum +
          ((v.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum)
    (N : ℕ) : ∃ m : ℕ, halfIndex u v N = (m : ℝ) := by
  obtain ⟨M, hM | hM⟩ := Nat.even_or_odd' N
  · subst hM
    obtain ⟨c, hc⟩ := even_dvd_list u v hbal L hL hu hv heven M
    refine ⟨c, ?_⟩
    unfold halfIndex
    rw [gamma_list_even, gamma_list_even, hc]
    have hpos : ((((v.map fun c => c * M).map Nat.factorial).prod : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast prod_fact_ne_zero _
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hpos]
  · subst hM
    obtain ⟨c0, hc0⟩ := odd_dvd_list u v hbal L hL hu hv hodd M
    rw [List.map_append, List.prod_append, List.map_append, List.prod_append] at hc0
    refine ⟨2^(((v.filter fun c => c % 2 = 1).sum - (u.filter fun c => c % 2 = 1).sum) *
      (2*M+1)) * c0, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hu' := gamma_list_odd u M
    have hv' := gamma_list_odd v M
    rw [hpar] at hu'
    have hab : (2:ℝ)^((v.filter fun c => c % 2 = 1).sum * (2*M+1)) =
        (2:ℝ)^((u.filter fun c => c % 2 = 1).sum * (2*M+1)) *
          (2:ℝ)^(((v.filter fun c => c % 2 = 1).sum - (u.filter fun c => c % 2 = 1).sum) *
            (2*M+1)) := by
      rw [← pow_add, ← add_mul]; congr 2; omega
    unfold halfIndex
    exact odd_int_algebra (gamma_list_ne_zero v _) (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by norm_num)) (by exact_mod_cast prod_fact_ne_zero _)
      (by exact_mod_cast prod_fact_ne_zero _) hu' hv' (by exact_mod_cast hc0) hab

/- Two cancellation lemmas, used only to check the first values of each sequence. -/

lemma cancel_two (m V A P B Q : ℕ) (hA : 0 < A) (hP : 0 < P) (h : m * A * P = B * Q)
    (hV : V * A * P = B * Q) : m = V :=
  Nat.eq_of_mul_eq_mul_right hA (Nat.eq_of_mul_eq_mul_right hP (h.trans hV.symm))

lemma cancel_one (m V A B : ℕ) (hA : 0 < A) (h : m * A = B) (hV : V * A = B) : m = V :=
  Nat.eq_of_mul_eq_mul_right hA (h.trans hV.symm)


end HI

/-- **Supercongruence for half-index factorial ratios.**
Let `u`, `v` be lists of natural numbers with the same sum and the same number of odd
entries. Whenever the half-index values at `n p^r` and `n p^(r-1)` are natural numbers
`m` and `m'`, they are congruent modulo `p^(3r)`, for every prime `p ≥ 5`. -/
theorem half_index_supercongruence (u v : List ℕ) (hbal : u.sum = v.sum)
    (hpar : (u.filter fun c => c % 2 = 1).length = (v.filter fun c => c % 2 = 1).length)
    (p n r : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) (m m' : ℕ)
    (hm : halfIndex u v (n * p ^ r) = (m : ℝ))
    (hm' : halfIndex u v (n * p ^ (r - 1)) = (m' : ℝ)) :
    m ≡ m' [MOD p ^ (3 * r)] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  · obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    rw [mul_assoc] at hm hm'
    exact HI.even_general hp h5 hr n' u v hbal m m'
      (HI.halfIndex_even_rel u v _ m hm) (HI.halfIndex_even_rel u v _ m' hm')
  · have hodd : ∀ s : ℕ, n * p ^ s % 2 = 1 := fun s => by
      simp [Nat.mul_mod, hn2, HI.pow_mod_two hp h5 s]
    obtain ⟨k, hk⟩ : ∃ k, n * p ^ r = 2 * k + 1 :=
      ⟨n * p ^ r / 2, by have := hodd r; omega⟩
    obtain ⟨k', hk'⟩ : ∃ k', n * p ^ (r - 1) = 2 * k' + 1 :=
      ⟨n * p ^ (r - 1) / 2, by have := hodd (r - 1); omega⟩
    rw [hk] at hm
    rw [hk'] at hm'
    have S1u := HI.odd_sum_eq u
    have S1v := HI.odd_sum_eq v
    have S2u := HI.two_tau_sum u
    have S2v := HI.two_tau_sum v
    have h1 := HI.halfIndex_odd_rel u v hpar k m hm
    have h1' := HI.halfIndex_odd_rel u v hpar k' m' hm'
    have hb : (u.map HI.tau).sum + ((v.filter fun c => c % 2 = 1).map fun c => c / 2).sum =
        (v.map HI.tau).sum + ((u.filter fun c => c % 2 = 1).map fun c => c / 2).sum := by omega
    have hl : ((v.filter fun c => c % 2 = 1).map fun c => c / 2).length =
        ((u.filter fun c => c % 2 = 1).map fun c => c / 2).length := by
      simp only [List.length_map]; exact hpar.symm
    have h2 : (v.filter fun c => c % 2 = 1).sum +
          2 * ((u.filter fun c => c % 2 = 1).map fun c => c / 2).sum =
        (u.filter fun c => c % 2 = 1).sum +
          2 * ((v.filter fun c => c % 2 = 1).map fun c => c / 2).sum := by omega
    exact HI.odd_general hp h5 hr hk.symm hk'.symm _ _ _ _ _ _ hb hl h2 m m' h1 h1'


/-- **Integrality criterion for half-index factorial ratios.**
Let every slope divide `L`. If the two finite families of inequalities below hold (one for
even indices, one for odd indices), and the odd slopes of `v` sum to at least those of `u`,
then every half-index value is a natural number. -/
theorem half_index_integral (u v : List ℕ) (L : ℕ) (hbal : u.sum = v.sum)
    (hpar : (u.filter fun c => c % 2 = 1).length = (v.filter fun c => c % 2 = 1).length)
    (hL : 0 < L) (hdiv : ∀ c ∈ u ++ v, 0 < c ∧ c ∣ L)
    (h2 : (u.filter fun c => c % 2 = 1).sum ≤ (v.filter fun c => c % 2 = 1).sum)
    (heven : ∀ K < L, (v.map fun c => K / (L / c)).sum ≤ (u.map fun c => K / (L / c)).sum)
    (hodd : ∀ K < 2 * L,
      (v.map fun c => K / (L / HI.tau c)).sum +
          ((u.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum ≤
        (u.map fun c => K / (L / HI.tau c)).sum +
          ((v.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum)
    (N : ℕ) : ∃ m : ℕ, halfIndex u v N = (m : ℝ) :=
  HI.integral_core u v L hbal hpar hL (fun c hc => hdiv c (List.mem_append_left v hc))
    (fun c hc => hdiv c (List.mem_append_right u hc)) h2 heven hodd N

/-- The half-index value as a natural number. -/
noncomputable def halfIndexNat (u v : List ℕ) (N : ℕ) : ℕ := (round (halfIndex u v N)).toNat

/-- **Both statements at once.** Under the finite criterion, the half-index values are natural
numbers and satisfy `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5`. -/
theorem half_index_main (u v : List ℕ) (L : ℕ) (hbal : u.sum = v.sum)
    (hpar : (u.filter fun c => c % 2 = 1).length = (v.filter fun c => c % 2 = 1).length)
    (hL : 0 < L) (hdiv : ∀ c ∈ u ++ v, 0 < c ∧ c ∣ L)
    (h2 : (u.filter fun c => c % 2 = 1).sum ≤ (v.filter fun c => c % 2 = 1).sum)
    (heven : ∀ K < L, (v.map fun c => K / (L / c)).sum ≤ (u.map fun c => K / (L / c)).sum)
    (hodd : ∀ K < 2 * L,
      (v.map fun c => K / (L / HI.tau c)).sum +
          ((u.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum ≤
        (u.map fun c => K / (L / HI.tau c)).sum +
          ((v.filter fun c => c % 2 = 1).map fun c => K / (2 * L / c)).sum) :
    (∀ N, halfIndex u v N = (halfIndexNat u v N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat u v (n * p ^ r) ≡ halfIndexNat u v (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  have hint : ∀ N, halfIndex u v N = (halfIndexNat u v N : ℝ) := by
    intro N
    obtain ⟨m, hm⟩ := half_index_integral u v L hbal hpar hL hdiv h2 heven hodd N
    unfold halfIndexNat
    rw [hm, round_natCast, Int.toNat_natCast]
  exact ⟨hint, fun p n r hp h5 hn hr =>
    half_index_supercongruence u v hbal hpar p n r hp h5 hn hr _ _ (hint _) (hint _)⟩


/- ### The eleven half-index sequences A364173 to A364184

Each is an instance of `half_index_main`; the hypotheses are closed by `decide`.
`halfIndex u v n` is the Gamma quotient with numerator slopes `u/2` and denominator
slopes `v/2`, so the lists below are the slopes of the parent sequence. -/

/-- OEIS A364173: `a(n) = (9n)! (2n)! (3n/2)! / ((9n/2)! (4n)! (3n)! n!)`, the half-index variant of A295440.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364173 :
    (∀ N, halfIndex [18, 4, 3] [9, 8, 6, 2] N = (halfIndexNat [18, 4, 3] [9, 8, 6, 2] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [18, 4, 3] [9, 8, 6, 2] (n * p ^ r) ≡
          halfIndexNat [18, 4, 3] [9, 8, 6, 2] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 72 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364173: `a(1) = 128`, `a(2) = 43758`. -/
theorem oeis_A364173_values :
    halfIndexNat [18, 4, 3] [9, 8, 6, 2] 1 = 128 ∧ halfIndexNat [18, 4, 3] [9, 8, 6, 2] 2 = 43758 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [18, 4, 3] [9, 8, 6, 2] (by decide) 0 _ (oeis_A364173.1 1)
    generalize halfIndexNat [18, 4, 3] [9, 8, 6, 2] 1 = m at h1 ⊢
    have hden : ((([9, 8, 6, 2].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([18, 4, 3].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [9, 4, 3, 1, 1] := by decide
    have hnum : ((([18, 4, 3].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([9, 8, 6, 2].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [9, 2, 3, 4] := by decide
    have hpd : ([18, 4, 3].filter fun c => c % 2 = 1).sum * (2*0+1) = 3 := by decide
    have hpn : ([9, 8, 6, 2].filter fun c => c % 2 = 1).sum * (2*0+1) = 9 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 128 * (([9, 4, 3, 1, 1] : List ℕ).map Nat.factorial).prod * 2^3 =
        (([9, 2, 3, 4] : List ℕ).map Nat.factorial).prod * 2^9 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([9, 4, 3, 1, 1] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^3 := by norm_num
    exact HI.cancel_two m 128 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [18, 4, 3] [9, 8, 6, 2] 1 _ (oeis_A364173.1 2)
    generalize halfIndexNat [18, 4, 3] [9, 8, 6, 2] 2 = m at h2 ⊢
    have hV : 43758 * ((([9, 8, 6, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([18, 4, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([9, 8, 6, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 43758 _ _ hA h2 hV

/-- OEIS A364174: `a(n) = (9n)! (5n/2)! (3n/2)! / ((5n)! (9n/2)! (3n)! (n/2)!)`, the half-index variant of A295442.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364174 :
    (∀ N, halfIndex [18, 5, 3] [10, 9, 6, 1] N = (halfIndexNat [18, 5, 3] [10, 9, 6, 1] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [18, 5, 3] [10, 9, 6, 1] (n * p ^ r) ≡
          halfIndexNat [18, 5, 3] [10, 9, 6, 1] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 90 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364174: `a(1) = 48`, `a(2) = 4862`. -/
theorem oeis_A364174_values :
    halfIndexNat [18, 5, 3] [10, 9, 6, 1] 1 = 48 ∧ halfIndexNat [18, 5, 3] [10, 9, 6, 1] 2 = 4862 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [18, 5, 3] [10, 9, 6, 1] (by decide) 0 _ (oeis_A364174.1 1)
    generalize halfIndexNat [18, 5, 3] [10, 9, 6, 1] 1 = m at h1 ⊢
    have hden : ((([10, 9, 6, 1].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([18, 5, 3].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [5, 9, 3, 1, 2, 1] := by decide
    have hnum : ((([18, 5, 3].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([10, 9, 6, 1].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [9, 5, 3, 4, 0] := by decide
    have hpd : ([18, 5, 3].filter fun c => c % 2 = 1).sum * (2*0+1) = 8 := by decide
    have hpn : ([10, 9, 6, 1].filter fun c => c % 2 = 1).sum * (2*0+1) = 10 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 48 * (([5, 9, 3, 1, 2, 1] : List ℕ).map Nat.factorial).prod * 2^8 =
        (([9, 5, 3, 4, 0] : List ℕ).map Nat.factorial).prod * 2^10 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([5, 9, 3, 1, 2, 1] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^8 := by norm_num
    exact HI.cancel_two m 48 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [18, 5, 3] [10, 9, 6, 1] 1 _ (oeis_A364174.1 2)
    generalize halfIndexNat [18, 5, 3] [10, 9, 6, 1] 2 = m at h2 ⊢
    have hV : 4862 * ((([10, 9, 6, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([18, 5, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([10, 9, 6, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 4862 _ _ hA h2 hV

/-- OEIS A364176: `a(n) = (15n)! (5n/2)! (2n)! / ((15n/2)! (6n)! (5n)! n!)`, the half-index variant of A295456.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364176 :
    (∀ N, halfIndex [30, 5, 4] [15, 12, 10, 2] N = (halfIndexNat [30, 5, 4] [15, 12, 10, 2] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [30, 5, 4] [15, 12, 10, 2] (n * p ^ r) ≡
          halfIndexNat [30, 5, 4] [15, 12, 10, 2] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 60 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364176: `a(1) = 7168`, `a(2) = 168043980`. -/
theorem oeis_A364176_values :
    halfIndexNat [30, 5, 4] [15, 12, 10, 2] 1 = 7168 ∧ halfIndexNat [30, 5, 4] [15, 12, 10, 2] 2 = 168043980 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [30, 5, 4] [15, 12, 10, 2] (by decide) 0 _ (oeis_A364176.1 1)
    generalize halfIndexNat [30, 5, 4] [15, 12, 10, 2] 1 = m at h1 ⊢
    have hden : ((([15, 12, 10, 2].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([30, 5, 4].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [15, 6, 5, 1, 2] := by decide
    have hnum : ((([30, 5, 4].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([15, 12, 10, 2].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [15, 5, 2, 7] := by decide
    have hpd : ([30, 5, 4].filter fun c => c % 2 = 1).sum * (2*0+1) = 5 := by decide
    have hpn : ([15, 12, 10, 2].filter fun c => c % 2 = 1).sum * (2*0+1) = 15 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 7168 * (([15, 6, 5, 1, 2] : List ℕ).map Nat.factorial).prod * 2^5 =
        (([15, 5, 2, 7] : List ℕ).map Nat.factorial).prod * 2^15 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([15, 6, 5, 1, 2] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^5 := by norm_num
    exact HI.cancel_two m 7168 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [30, 5, 4] [15, 12, 10, 2] 1 _ (oeis_A364176.1 2)
    generalize halfIndexNat [30, 5, 4] [15, 12, 10, 2] 2 = m at h2 ⊢
    have hV : 168043980 * ((([15, 12, 10, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([30, 5, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([15, 12, 10, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 168043980 _ _ hA h2 hV

/-- OEIS A364177: `a(n) = (15n)! (5n/2)! (2n)! / ((15n/2)! (5n)! (4n)! (3n)!)`, the half-index variant of A295458.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364177 :
    (∀ N, halfIndex [30, 5, 4] [15, 10, 8, 6] N = (halfIndexNat [30, 5, 4] [15, 10, 8, 6] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [30, 5, 4] [15, 10, 8, 6] (n * p ^ r) ≡
          halfIndexNat [30, 5, 4] [15, 10, 8, 6] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 120 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364177: `a(1) = 35840`, `a(2) = 5545451340`. -/
theorem oeis_A364177_values :
    halfIndexNat [30, 5, 4] [15, 10, 8, 6] 1 = 35840 ∧ halfIndexNat [30, 5, 4] [15, 10, 8, 6] 2 = 5545451340 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [30, 5, 4] [15, 10, 8, 6] (by decide) 0 _ (oeis_A364177.1 1)
    generalize halfIndexNat [30, 5, 4] [15, 10, 8, 6] 1 = m at h1 ⊢
    have hden : ((([15, 10, 8, 6].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([30, 5, 4].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [15, 5, 4, 3, 2] := by decide
    have hnum : ((([30, 5, 4].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([15, 10, 8, 6].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [15, 5, 2, 7] := by decide
    have hpd : ([30, 5, 4].filter fun c => c % 2 = 1).sum * (2*0+1) = 5 := by decide
    have hpn : ([15, 10, 8, 6].filter fun c => c % 2 = 1).sum * (2*0+1) = 15 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 35840 * (([15, 5, 4, 3, 2] : List ℕ).map Nat.factorial).prod * 2^5 =
        (([15, 5, 2, 7] : List ℕ).map Nat.factorial).prod * 2^15 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([15, 5, 4, 3, 2] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^5 := by norm_num
    exact HI.cancel_two m 35840 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [30, 5, 4] [15, 10, 8, 6] 1 _ (oeis_A364177.1 2)
    generalize halfIndexNat [30, 5, 4] [15, 10, 8, 6] 2 = m at h2 ⊢
    have hV : 5545451340 * ((([15, 10, 8, 6] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([30, 5, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([15, 10, 8, 6] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 5545451340 _ _ hA h2 hV

/-- OEIS A364178: `a(n) = (10n)! (3n)! (n/2)! / ((6n)! (5n)! (3n/2)! n!)`, the half-index variant of A295470.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364178 :
    (∀ N, halfIndex [20, 6, 1] [12, 10, 3, 2] N = (halfIndexNat [20, 6, 1] [12, 10, 3, 2] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [20, 6, 1] [12, 10, 3, 2] (n * p ^ r) ≡
          halfIndexNat [20, 6, 1] [12, 10, 3, 2] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 60 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364178: `a(1) = 168`, `a(2) = 83980`. -/
theorem oeis_A364178_values :
    halfIndexNat [20, 6, 1] [12, 10, 3, 2] 1 = 168 ∧ halfIndexNat [20, 6, 1] [12, 10, 3, 2] 2 = 83980 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [20, 6, 1] [12, 10, 3, 2] (by decide) 0 _ (oeis_A364178.1 1)
    generalize halfIndexNat [20, 6, 1] [12, 10, 3, 2] 1 = m at h1 ⊢
    have hden : ((([12, 10, 3, 2].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([20, 6, 1].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [6, 5, 3, 1, 0] := by decide
    have hnum : ((([20, 6, 1].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([12, 10, 3, 2].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [10, 3, 1, 1] := by decide
    have hpd : ([20, 6, 1].filter fun c => c % 2 = 1).sum * (2*0+1) = 1 := by decide
    have hpn : ([12, 10, 3, 2].filter fun c => c % 2 = 1).sum * (2*0+1) = 3 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 168 * (([6, 5, 3, 1, 0] : List ℕ).map Nat.factorial).prod * 2^1 =
        (([10, 3, 1, 1] : List ℕ).map Nat.factorial).prod * 2^3 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([6, 5, 3, 1, 0] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^1 := by norm_num
    exact HI.cancel_two m 168 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [20, 6, 1] [12, 10, 3, 2] 1 _ (oeis_A364178.1 2)
    generalize halfIndexNat [20, 6, 1] [12, 10, 3, 2] 2 = m at h2 ⊢
    have hV : 83980 * ((([12, 10, 3, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([20, 6, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([12, 10, 3, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 83980 _ _ hA h2 hV

/-- OEIS A364179: `a(n) = (10n)! (n/2)! / ((5n)! (4n)! (3n/2)!)`, the half-index variant of A295471.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364179 :
    (∀ N, halfIndex [20, 1] [10, 8, 3] N = (halfIndexNat [20, 1] [10, 8, 3] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [20, 1] [10, 8, 3] (n * p ^ r) ≡
          halfIndexNat [20, 1] [10, 8, 3] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 120 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364179: `a(1) = 840`, `a(2) = 2771340`. -/
theorem oeis_A364179_values :
    halfIndexNat [20, 1] [10, 8, 3] 1 = 840 ∧ halfIndexNat [20, 1] [10, 8, 3] 2 = 2771340 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [20, 1] [10, 8, 3] (by decide) 0 _ (oeis_A364179.1 1)
    generalize halfIndexNat [20, 1] [10, 8, 3] 1 = m at h1 ⊢
    have hden : ((([10, 8, 3].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([20, 1].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [5, 4, 3, 0] := by decide
    have hnum : ((([20, 1].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([10, 8, 3].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [10, 1, 1] := by decide
    have hpd : ([20, 1].filter fun c => c % 2 = 1).sum * (2*0+1) = 1 := by decide
    have hpn : ([10, 8, 3].filter fun c => c % 2 = 1).sum * (2*0+1) = 3 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 840 * (([5, 4, 3, 0] : List ℕ).map Nat.factorial).prod * 2^1 =
        (([10, 1, 1] : List ℕ).map Nat.factorial).prod * 2^3 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([5, 4, 3, 0] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^1 := by norm_num
    exact HI.cancel_two m 840 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [20, 1] [10, 8, 3] 1 _ (oeis_A364179.1 2)
    generalize halfIndexNat [20, 1] [10, 8, 3] 2 = m at h2 ⊢
    have hV : 2771340 * ((([10, 8, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([20, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([10, 8, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 2771340 _ _ hA h2 hV

/-- OEIS A364180: `a(n) = (10n)! (n/2)! / ((5n)! (7n/2)! (2n)!)`, the half-index variant of A061164.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364180 :
    (∀ N, halfIndex [20, 1] [10, 7, 4] N = (halfIndexNat [20, 1] [10, 7, 4] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [20, 1] [10, 7, 4] (n * p ^ r) ≡
          halfIndexNat [20, 1] [10, 7, 4] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 140 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364180: `a(1) = 1152`, `a(2) = 5542680`. -/
theorem oeis_A364180_values :
    halfIndexNat [20, 1] [10, 7, 4] 1 = 1152 ∧ halfIndexNat [20, 1] [10, 7, 4] 2 = 5542680 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [20, 1] [10, 7, 4] (by decide) 0 _ (oeis_A364180.1 1)
    generalize halfIndexNat [20, 1] [10, 7, 4] 1 = m at h1 ⊢
    have hden : ((([10, 7, 4].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([20, 1].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [5, 7, 2, 0] := by decide
    have hnum : ((([20, 1].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([10, 7, 4].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [10, 1, 3] := by decide
    have hpd : ([20, 1].filter fun c => c % 2 = 1).sum * (2*0+1) = 1 := by decide
    have hpn : ([10, 7, 4].filter fun c => c % 2 = 1).sum * (2*0+1) = 7 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 1152 * (([5, 7, 2, 0] : List ℕ).map Nat.factorial).prod * 2^1 =
        (([10, 1, 3] : List ℕ).map Nat.factorial).prod * 2^7 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([5, 7, 2, 0] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^1 := by norm_num
    exact HI.cancel_two m 1152 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [20, 1] [10, 7, 4] 1 _ (oeis_A364180.1 2)
    generalize halfIndexNat [20, 1] [10, 7, 4] 2 = m at h2 ⊢
    have hV : 5542680 * ((([10, 7, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([20, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([10, 7, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 5542680 _ _ hA h2 hV

/-- OEIS A364181: `a(n) = (10n)! (3n/2)! / ((5n)! (9n/2)! (2n)!)`, the half-index variant of A295475.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364181 :
    (∀ N, halfIndex [20, 3] [10, 9, 4] N = (halfIndexNat [20, 3] [10, 9, 4] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [20, 3] [10, 9, 4] (n * p ^ r) ≡
          halfIndexNat [20, 3] [10, 9, 4] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 180 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364181: `a(1) = 384`, `a(2) = 461890`. -/
theorem oeis_A364181_values :
    halfIndexNat [20, 3] [10, 9, 4] 1 = 384 ∧ halfIndexNat [20, 3] [10, 9, 4] 2 = 461890 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [20, 3] [10, 9, 4] (by decide) 0 _ (oeis_A364181.1 1)
    generalize halfIndexNat [20, 3] [10, 9, 4] 1 = m at h1 ⊢
    have hden : ((([10, 9, 4].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([20, 3].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [5, 9, 2, 1] := by decide
    have hnum : ((([20, 3].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([10, 9, 4].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [10, 3, 4] := by decide
    have hpd : ([20, 3].filter fun c => c % 2 = 1).sum * (2*0+1) = 3 := by decide
    have hpn : ([10, 9, 4].filter fun c => c % 2 = 1).sum * (2*0+1) = 9 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 384 * (([5, 9, 2, 1] : List ℕ).map Nat.factorial).prod * 2^3 =
        (([10, 3, 4] : List ℕ).map Nat.factorial).prod * 2^9 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([5, 9, 2, 1] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^3 := by norm_num
    exact HI.cancel_two m 384 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [20, 3] [10, 9, 4] 1 _ (oeis_A364181.1 2)
    generalize halfIndexNat [20, 3] [10, 9, 4] 2 = m at h2 ⊢
    have hV : 461890 * ((([10, 9, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([20, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([10, 9, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 461890 _ _ hA h2 hV

/-- OEIS A364182: `a(n) = (12n)! (n/2)! / ((6n)! (4n)! (5n/2)!)`, the half-index variant of A295477.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364182 :
    (∀ N, halfIndex [24, 1] [12, 8, 5] N = (halfIndexNat [24, 1] [12, 8, 5] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [24, 1] [12, 8, 5] (n * p ^ r) ≡
          halfIndexNat [24, 1] [12, 8, 5] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 120 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364182: `a(1) = 7392`, `a(2) = 267711444`. -/
theorem oeis_A364182_values :
    halfIndexNat [24, 1] [12, 8, 5] 1 = 7392 ∧ halfIndexNat [24, 1] [12, 8, 5] 2 = 267711444 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [24, 1] [12, 8, 5] (by decide) 0 _ (oeis_A364182.1 1)
    generalize halfIndexNat [24, 1] [12, 8, 5] 1 = m at h1 ⊢
    have hden : ((([12, 8, 5].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([24, 1].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [6, 4, 5, 0] := by decide
    have hnum : ((([24, 1].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([12, 8, 5].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [12, 1, 2] := by decide
    have hpd : ([24, 1].filter fun c => c % 2 = 1).sum * (2*0+1) = 1 := by decide
    have hpn : ([12, 8, 5].filter fun c => c % 2 = 1).sum * (2*0+1) = 5 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 7392 * (([6, 4, 5, 0] : List ℕ).map Nat.factorial).prod * 2^1 =
        (([12, 1, 2] : List ℕ).map Nat.factorial).prod * 2^5 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([6, 4, 5, 0] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^1 := by norm_num
    exact HI.cancel_two m 7392 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [24, 1] [12, 8, 5] 1 _ (oeis_A364182.1 2)
    generalize halfIndexNat [24, 1] [12, 8, 5] 2 = m at h2 ⊢
    have hV : 267711444 * ((([12, 8, 5] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([24, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([12, 8, 5] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 267711444 _ _ hA h2 hV

/-- OEIS A364183: `a(n) = (12n)! (2n)! (n/2)! / ((6n)! (4n)! (7n/2)! n!)`, the half-index variant of A295479.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364183 :
    (∀ N, halfIndex [24, 4, 1] [12, 8, 7, 2] N = (halfIndexNat [24, 4, 1] [12, 8, 7, 2] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [24, 4, 1] [12, 8, 7, 2] (n * p ^ r) ≡
          halfIndexNat [24, 4, 1] [12, 8, 7, 2] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 168 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364183: `a(1) = 4224`, `a(2) = 76488984`. -/
theorem oeis_A364183_values :
    halfIndexNat [24, 4, 1] [12, 8, 7, 2] 1 = 4224 ∧ halfIndexNat [24, 4, 1] [12, 8, 7, 2] 2 = 76488984 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [24, 4, 1] [12, 8, 7, 2] (by decide) 0 _ (oeis_A364183.1 1)
    generalize halfIndexNat [24, 4, 1] [12, 8, 7, 2] 1 = m at h1 ⊢
    have hden : ((([12, 8, 7, 2].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([24, 4, 1].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [6, 4, 7, 1, 0] := by decide
    have hnum : ((([24, 4, 1].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([12, 8, 7, 2].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [12, 2, 1, 3] := by decide
    have hpd : ([24, 4, 1].filter fun c => c % 2 = 1).sum * (2*0+1) = 1 := by decide
    have hpn : ([12, 8, 7, 2].filter fun c => c % 2 = 1).sum * (2*0+1) = 7 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 4224 * (([6, 4, 7, 1, 0] : List ℕ).map Nat.factorial).prod * 2^1 =
        (([12, 2, 1, 3] : List ℕ).map Nat.factorial).prod * 2^7 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([6, 4, 7, 1, 0] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^1 := by norm_num
    exact HI.cancel_two m 4224 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [24, 4, 1] [12, 8, 7, 2] 1 _ (oeis_A364183.1 2)
    generalize halfIndexNat [24, 4, 1] [12, 8, 7, 2] 2 = m at h2 ⊢
    have hV : 76488984 * ((([12, 8, 7, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([24, 4, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([12, 8, 7, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 76488984 _ _ hA h2 hV

/-- OEIS A364184: `a(n) = (12n)! (2n)! (3n/2)! / ((6n)! (9n/2)! (4n)! n!)`, the half-index variant of A295481.
The values are natural numbers and satisfy Bala's supercongruence. -/
theorem oeis_A364184 :
    (∀ N, halfIndex [24, 4, 3] [12, 9, 8, 2] N = (halfIndexNat [24, 4, 3] [12, 9, 8, 2] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [24, 4, 3] [12, 9, 8, 2] (n * p ^ r) ≡
          halfIndexNat [24, 4, 3] [12, 9, 8, 2] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 72 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The definition agrees with the OEIS data for A364184: `a(1) = 1408`, `a(2) = 6374082`. -/
theorem oeis_A364184_values :
    halfIndexNat [24, 4, 3] [12, 9, 8, 2] 1 = 1408 ∧ halfIndexNat [24, 4, 3] [12, 9, 8, 2] 2 = 6374082 := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel [24, 4, 3] [12, 9, 8, 2] (by decide) 0 _ (oeis_A364184.1 1)
    generalize halfIndexNat [24, 4, 3] [12, 9, 8, 2] 1 = m at h1 ⊢
    have hden : ((([12, 9, 8, 2].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([24, 4, 3].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [6, 9, 4, 1, 1] := by decide
    have hnum : ((([24, 4, 3].map HI.tau).map fun c => c * (2*0+1)) ++
        ((([12, 9, 8, 2].filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = [12, 2, 3, 4] := by decide
    have hpd : ([24, 4, 3].filter fun c => c % 2 = 1).sum * (2*0+1) = 3 := by decide
    have hpn : ([12, 9, 8, 2].filter fun c => c % 2 = 1).sum * (2*0+1) = 9 := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : 1408 * (([6, 9, 4, 1, 1] : List ℕ).map Nat.factorial).prod * 2^3 =
        (([12, 2, 3, 4] : List ℕ).map Nat.factorial).prod * 2^9 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (([6, 9, 4, 1, 1] : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^3 := by norm_num
    exact HI.cancel_two m 1408 _ _ _ _ hA hP h1 hV
  · have h2 := HI.halfIndex_even_rel [24, 4, 3] [12, 9, 8, 2] 1 _ (oeis_A364184.1 2)
    generalize halfIndexNat [24, 4, 3] [12, 9, 8, 2] 2 = m at h2 ⊢
    have hV : 6374082 * ((([12, 9, 8, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
        ((([24, 4, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < ((([12, 9, 8, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    exact HI.cancel_one m 6374082 _ _ hA h2 hV

/- ### Three more parents from the Bajaj-Burns half-index corollary

Their half-index variants have no OEIS entry of their own; the value at index 2 is
checked against the first term of the parent sequence. -/

/-- The half-index variant of OEIS A295460, whose terms are `(30n)! (3n)! (2n)! / ((15n)! (10n)! (6n)! (4n)!)`:
the values are natural numbers and satisfy the `p^(3r)` supercongruence. -/
theorem half_index_A295460 :
    (∀ N, halfIndex [30, 3, 2] [15, 10, 6, 4] N = (halfIndexNat [30, 3, 2] [15, 10, 6, 4] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [30, 3, 2] [15, 10, 6, 4] (n * p ^ r) ≡
          halfIndexNat [30, 3, 2] [15, 10, 6, 4] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 60 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- At index 2 the value is the first term of A295460: `38818159380`. -/
theorem half_index_A295460_value : halfIndexNat [30, 3, 2] [15, 10, 6, 4] 2 = 38818159380 := by
  have h2 := HI.halfIndex_even_rel [30, 3, 2] [15, 10, 6, 4] 1 _ (half_index_A295460.1 2)
  generalize halfIndexNat [30, 3, 2] [15, 10, 6, 4] 2 = m at h2 ⊢
  have hV : 38818159380 * ((([15, 10, 6, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
      ((([30, 3, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num [Nat.factorial]
  have hA : 0 < ((([15, 10, 6, 4] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
    Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
  exact HI.cancel_one m 38818159380 _ _ hA h2 hV

/-- The half-index variant of OEIS A295465, whose terms are `(30n)! (5n)! (3n)! / ((15n)! (12n)! (10n)! n!)`:
the values are natural numbers and satisfy the `p^(3r)` supercongruence. -/
theorem half_index_A295465 :
    (∀ N, halfIndex [30, 5, 3] [15, 12, 10, 1] N = (halfIndexNat [30, 5, 3] [15, 12, 10, 1] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [30, 5, 3] [15, 12, 10, 1] (n * p ^ r) ≡
          halfIndexNat [30, 5, 3] [15, 12, 10, 1] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 60 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- At index 2 the value is the first term of A295465: `84021990`. -/
theorem half_index_A295465_value : halfIndexNat [30, 5, 3] [15, 12, 10, 1] 2 = 84021990 := by
  have h2 := HI.halfIndex_even_rel [30, 5, 3] [15, 12, 10, 1] 1 _ (half_index_A295465.1 2)
  generalize halfIndexNat [30, 5, 3] [15, 12, 10, 1] 2 = m at h2 ⊢
  have hV : 84021990 * ((([15, 12, 10, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
      ((([30, 5, 3] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num [Nat.factorial]
  have hA : 0 < ((([15, 12, 10, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
    Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
  exact HI.cancel_one m 84021990 _ _ hA h2 hV

/-- The half-index variant of OEIS A295468, whose terms are `(30n)! (5n)! (3n)! (2n)! / ((15n)! (10n)! (8n)! (6n)! n!)`:
the values are natural numbers and satisfy the `p^(3r)` supercongruence. -/
theorem half_index_A295468 :
    (∀ N, halfIndex [30, 5, 3, 2] [15, 10, 8, 6, 1] N = (halfIndexNat [30, 5, 3, 2] [15, 10, 8, 6, 1] N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat [30, 5, 3, 2] [15, 10, 8, 6, 1] (n * p ^ r) ≡
          halfIndexNat [30, 5, 3, 2] [15, 10, 8, 6, 1] (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ 120 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- At index 2 the value is the first term of A295468: `2772725670`. -/
theorem half_index_A295468_value : halfIndexNat [30, 5, 3, 2] [15, 10, 8, 6, 1] 2 = 2772725670 := by
  have h2 := HI.halfIndex_even_rel [30, 5, 3, 2] [15, 10, 8, 6, 1] 1 _ (half_index_A295468.1 2)
  generalize halfIndexNat [30, 5, 3, 2] [15, 10, 8, 6, 1] 2 = m at h2 ⊢
  have hV : 2772725670 * ((([15, 10, 8, 6, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
      ((([30, 5, 3, 2] : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num [Nat.factorial]
  have hA : 0 < ((([15, 10, 8, 6, 1] : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
    Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
  exact HI.cancel_one m 2772725670 _ _ hA h2 hV
