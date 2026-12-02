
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

