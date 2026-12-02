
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
