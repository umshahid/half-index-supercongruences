# Half-index factorial ratios: a general supercongruence and integrality criterion in Lean 4

Status as of 2026-12-01. One Lean file, `HalfIndex.lean` (2,146 lines), proves two general
theorems about half-index values of factorial ratios and applies them to fourteen sequences,
including all eleven half-index entries of Peter Bala's OEIS family A364172–A364184.

Read "Prior work" and "How it was checked" before citing anything from here.

## Setting

For lists of natural numbers `u`, `v` (the slopes) and a natural number `N`, put

    halfIndex u v N = ∏_{c ∈ u} Γ(cN/2 + 1) / ∏_{c ∈ v} Γ(cN/2 + 1).

If `F(n) = ∏ (u_i n)! / ∏ (v_j n)!` is a factorial ratio, this is `F(N/2)` with fractional
factorials read as Gamma values. Bala's entries are of this form: for example A364174,
`(9n)!(5n/2)!(3n/2)! / ((5n)!(9n/2)!(3n)!(n/2)!)`, is `halfIndex [18,5,3] [10,9,6,1] n`.

## The theorems

**1. Supercongruence (`half_index_supercongruence`).** Let `u`, `v` have the same sum and the
same number of odd entries. Let `p ≥ 5` be prime and `n, r ≥ 1`. If
`halfIndex u v (n p^r) = m` and `halfIndex u v (n p^(r-1)) = m'` for natural numbers
`m`, `m'`, then `m ≡ m' (mod p^(3r))`.

There is no integrality hypothesis on the whole sequence and no assumption that the parent
ratio is integral: only the two values involved have to be natural numbers.

**2. Integrality criterion (`half_index_integral`).** Let `u`, `v` have the same sum and the
same number of odd entries, let every slope be positive and divide `L`, and let the odd
slopes of `u` sum to at most those of `v`. Write `τ(c) = c/2` for even `c` and `τ(c) = c` for
odd `c`. If

    Σ_{c ∈ v} ⌊K/(L/c)⌋ ≤ Σ_{c ∈ u} ⌊K/(L/c)⌋                                   for all K < L,

    Σ_{c ∈ v} ⌊K/(L/τ(c))⌋ + Σ_{c ∈ u odd} ⌊K/(2L/c)⌋
        ≤ Σ_{c ∈ u} ⌊K/(L/τ(c))⌋ + Σ_{c ∈ v odd} ⌊K/(2L/c)⌋                     for all K < 2L,

then `halfIndex u v N` is a natural number for every `N`. Both conditions are finite and
decidable; in the instances Lean discharges them with `decide`.

**3. Both together (`half_index_main`).** Under the hypotheses of 2, with
`halfIndexNat u v N = (round (halfIndex u v N)).toNat`: `halfIndex u v N = halfIndexNat u v N`
for all `N`, and `halfIndexNat u v (n p^r) ≡ halfIndexNat u v (n p^(r-1)) (mod p^(3r))`.

## Instances

Each is one application of `half_index_main`. The theorem `oeis_A3641xx_values` in the file
proves that `a(1)` and `a(2)` equal the OEIS data.

| OEIS | parent | `u` | `v` | a(1), a(2) |
|---|---|---|---|---|
| A364173 | A295440 | 18, 4, 3 | 9, 8, 6, 2 | 128, 43758 |
| A364174 | A295442 | 18, 5, 3 | 10, 9, 6, 1 | 48, 4862 |
| A364176 | A295456 | 30, 5, 4 | 15, 12, 10, 2 | 7168, 168043980 |
| A364177 | A295458 | 30, 5, 4 | 15, 10, 8, 6 | 35840, 5545451340 |
| A364178 | A295470 | 20, 6, 1 | 12, 10, 3, 2 | 168, 83980 |
| A364179 | A295471 | 20, 1 | 10, 8, 3 | 840, 2771340 |
| A364180 | A061164 | 20, 1 | 10, 7, 4 | 1152, 5542680 |
| A364181 | A295475 | 20, 3 | 10, 9, 4 | 384, 461890 |
| A364182 | A295477 | 24, 1 | 12, 8, 5 | 7392, 267711444 |
| A364183 | A295479 | 24, 4, 1 | 12, 8, 7, 2 | 4224, 76488984 |
| A364184 | A295481 | 24, 4, 3 | 12, 9, 8, 2 | 1408, 6374082 |

Three more parents, whose half-index variants have no OEIS entry of their own
(`half_index_A2954xx`; the value at index 2 is checked against the parent's first term):
A295460 (`30,3,2 / 15,10,6,4`), A295465 (`30,5,3 / 15,12,10,1`),
A295468 (`30,5,3,2 / 15,10,8,6,1`).

## Prior work (searched 2026-12-01)

- **R. A. Bajaj and A. Burns**, `rbajaj5/a183068-supercongruence`, August 2026,
  `related-results/BoberHalfIndexIntegralityTheorem.md` ("complete elementary proof
  candidate", by its own label not reviewed and not machine-checked). Their theorem: for an
  integral balanced ratio with equally many odd slopes above and below, `F(N/2)` is
  `p`-integral at odd primes, is an integer when a 2-adic digit-sum expression is
  non-negative, and satisfies `F(np^r/2) ≡ F(np^(r-1)/2) (mod p^(3r))` for `p ≥ 5`. Their
  corollary lists eleven parents: A295456, A295458, A295460, A295465, A295468, A295470,
  A295471, A295475, A295477, A295479, A295481. A separate note of theirs treats A364173.
- **How this file relates to it.** Theorem 1 is their congruence, for arbitrary lists, with a
  weaker hypothesis (two values natural instead of the parent being integral). Theorem 2 is
  **not** their integrality argument: it is a single finite check that covers every prime at
  once, with no separate treatment of the prime 2. Their odd-prime Landau argument and their
  2-adic digit-sum formula are not formalized here. All eleven parents of their corollary are
  among the fourteen instances.
- **A364174 (parent A295442) and A364180 (parent A061164)** are not in their corollary, and
  no proof of integrality for either was found anywhere. For these two the integrality
  result appears to be new; the search was a few hours of web and repository lookups.
- **Lean proofs elsewhere.** A364173 and A364176 have accepted proofs in the Epoch AI OEIS Open
  runs (for A364173 the statement takes integrality as a hypothesis); A364178 has Lean
  proofs in `Ahmedouyahya/bala-supercongruences` and `quietofwinter/solved-conjectures`. On
  lefttosolve.com, A364173, A364176, A364177, A364178, A364179 and A364181 are marked solved;
  A364174, A364180, A364182, A364183 and A364184 were unsolved on 2026-12-01. No Lean proof
  of the general statement was found.

## Proof outline

1. **Gamma to factorials.** At an even index `2M`, `Γ(c·2M/2 + 1) = (cM)!`. At an odd index
   `N = 2k+1`: an even slope gives `Γ = ((c/2)N)!`, and for an odd slope `c = 2j+1` Legendre's
   duplication formula gives `Γ(cN/2 + 1) · 2^(cN) · (jN + k)! = (cN)! · √π`. Over a list
   this is one multiplicative identity (`gamma_list_odd`); the powers of `√π` cancel because
   the two lists have equally many odd slopes.
2. **One step down.** Write `a! = p^⌊a/p⌋ ⌊a/p⌋! F(a)`, with `F(a)` the product of the
   integers up to `a` prime to `p` (`pf` in the file, `fact_split`). Dividing every argument
   by `p` maps the arguments at `N = np^r` to those at `N/p` (`⌊(jN + k)/p⌋ = jN' + k'`), the
   powers of `p` balance, and the relation at `N` divided by the relation at `N/p` is an
   identity between products of `F` (`step_int`).
3. **Evaluating `F` modulo `p^(3r)`.** Write `q = p^r` and `1/m` for the inverse of `m`
   modulo `p^(3r)` (`uinv`, zero when `p ∣ m`).
   - `q² Σ_{m<q} 1/m² = 0`: the substitution `m ↦ 2m` permutes the residues and multiplies
     the sum by `1/4`, so three times the sum vanishes (`sum_sq_uinv_block`). Pairing `m`
     with `q − m` then gives `q Σ_{m<q} 1/m = 0` (`sum_uinv_block`).
   - Hence `F(Mq) ≡ Φ^M` with `Φ = F(q)` (`pf_block`), so `F(cN) ≡ Φ^(cn)`.
   - For odd `N = 2k+1`: `F(jN + k) ≡ Φ^(jn) · Ψ · E^j`, where `Ψ = F(k)` is a unit and
     `E = ∏_{i≤k} (1 + N/i)` (`odd_facts`). The power `E^j` comes from
     `∏(1 + jN/i) = (∏(1 + N/i))^j` to second order (`prod_scale_pow`).
   - `E · 2^(4(k−k')) = 1`: the `p`-free part of `(2k)!` is computed twice, once pairing `i`
     with `N − i` and once separating `2i` from `N − 2i`. Comparing gives
     `∏(1 − N/i) = 4^(k−k') ∏(1 − N/(2i))` (`two_power_rel`), and to second order this
     forces `E · 16^(k−k') = 1` (`exp_two_power`).
4. **Bookkeeping.** With equal sums and equal numbers of odd slopes, the exponents of `Φ`,
   `Ψ` and 2 agree on both sides, so the two values are congruent (`odd_general`,
   `even_general`).
5. **Integrality.** By Legendre's formula, divisibility of products of factorials follows
   from inequalities between sums of floors for every `q ≥ 1` (`dvd_of_floors`). Writing the
   index as `qw + b`, each floor is `⌊K/e⌋` for `K = ⌊Lb/q⌋` (even index) or
   `K = ⌊L(2b+1)/q⌋` (odd index), using `⌊(cb + j)/q⌋ = ⌊c(2b+1)/(2q)⌋` for odd `c = 2j+1`.

## Where the text comes from

Every line of the file was written for it. Layout (`src/parts/`):

| Part | Lines | Content |
|---|---|---|
| header | 19 | the definition `halfIndex` |
| core 1 | 398 | units modulo `p^K`, the `p`-free factorial, second-order products, reindexing |
| core 2 | 221 | inverse power sums and the block congruence |
| core 3 | 167 | the odd index: the power-of-two identity and `odd_facts` |
| helpers | 54 | floor lemmas, Legendre duplication at half-integers |
| general congruence | 255 | lists of slopes, `even_general`, `odd_general` |
| Gamma to factorials | 151 | `halfIndex` at even and odd index as factorial quotients |
| integrality criterion | 228 | Legendre's formula and the finite floor check |
| main theorems | 89 | the three theorems stated above |
| instances | 564 | fourteen sequences with value checks, generated by `src/gen_instances.py` |

**History, and what is still owed to an earlier proof.** The first version of this file
(same statements, never published) took its `p`-adic lemmas, 583 lines, verbatim from the
accepted proof of
`oeis_364173_conjecture_0` in Epoch AI's OEIS Open results (run
`oeis-open-lite-fable51-wm0v421z5ygi8f6b`, commit `cbb7cb65`). A line-by-line comparison
later showed that about 30 set-up lines in the two congruence proofs, the parity split in
the main theorem and two one-line Gamma lemmas had also been adapted from that file. That
repository has no licence, so all of it was replaced on 2026-12-01, before publication: the
core was written again from the mathematics and the adapted passages were reformulated.

What remains in common is the method, and it should be credited: the `p`-free factorial,
the inverse extended by zero at multiples of `p`, the second-order expansion of
`∏(1 + X w_i)` when `X³ = 0`, the `m ↦ 2m` argument for the inverse-square sum, and the
overall order of the intermediate statements. The implementation differs throughout, and the
power of two at odd index is obtained from a different identity (step 3 above) than in that
proof, which uses a product over odd numbers.

Measured against that file (891 lines) after normalising whitespace: no line of 30 or more
characters is identical; five lines of 20 or more are (`by_cases h : p ∣ M + 1` twice and
`rw [← prod_mul_distrib]` three times); the longest identical run is three lines of
induction boilerplate; one declaration name is shared (`isUnit_two`). About 70 lines are
similar without being identical. Most are definitions and lemma statements of the same
facts, which can hardly be written another way; the rest are one-line steps and standard
idioms.

## How it was checked

1. `lake build` (Lean v4.27.0, Mathlib v4.27.0, revisions pinned in `lake-manifest.json`;
   the file imports only `Mathlib`): builds with no errors and no warnings. The GitHub
   workflow repeats this and the next two checks on every push.
2. `#print axioms` on all 31 theorems (`axioms.log`): `propext`, `Classical.choice`,
   `Quot.sound` in every case.
3. No `sorry`, `admit`, `native_decide` or added axiom in the file.
4. Each `oeis_A3641xx_values` theorem pins `a(1)` and `a(2)` to the OEIS data, read from
   oeis.org on 2026-12-01.
5. `src/general_check.py` (exact arithmetic and 250-digit Gamma evaluation) confirms for each
   of the eleven: the closed forms match the Gamma definition, the two finite checks hold,
   values are integers for `N < 300`, and the congruence holds on sample `(p, r, n)`.

**Not done.** Comparator was not run. The proofs have been checked by Lean only: neither
they nor the formal statements, which were written here, have had an independent review. In
particular nobody else has confirmed that `halfIndex` is the right reading of the OEIS
definitions beyond the value checks in item 4.

## Credit

- Peter Bala stated the conjectures on the OEIS entries.
- R. A. Bajaj and A. Burns proved the half-index theorem on paper; the congruence theorem
  here formalizes theirs.
- The method of the `p`-adic core follows the Epoch OEIS Open proof of
  `oeis_364173_conjecture_0`. No text from that repository is in this one (see "Where the
  text comes from" for the measurement and for what is still shared).

AI-assisted (Claude, Anthropic).
