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

