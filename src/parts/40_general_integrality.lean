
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

