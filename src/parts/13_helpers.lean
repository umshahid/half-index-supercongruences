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
