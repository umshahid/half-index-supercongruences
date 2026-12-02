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

