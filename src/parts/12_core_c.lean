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

