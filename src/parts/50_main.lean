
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

