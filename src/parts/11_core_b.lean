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

