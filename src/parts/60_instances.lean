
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
