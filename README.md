# Half-index factorial ratios in Lean 4

[![build](https://github.com/umshahid/half-index-supercongruences/actions/workflows/build.yml/badge.svg)](https://github.com/umshahid/half-index-supercongruences/actions/workflows/build.yml)

One Lean 4 file, [`HalfIndex.lean`](HalfIndex.lean), proves a general `p^(3r)`
supercongruence and an integrality criterion for half-index values of factorial ratios, and
applies them to fourteen sequences. Among them are all eleven half-index entries of Peter
Bala's OEIS family A364172–A364184. Most of these results were first proved on paper by
others; see [Prior work and credit](#prior-work-and-credit).

## What is proved

For lists of natural numbers `u`, `v` (the slopes) and a natural number `N`, put

    halfIndex u v N = ∏_{c ∈ u} Γ(cN/2 + 1) / ∏_{c ∈ v} Γ(cN/2 + 1).

If `F(n) = ∏ (u_i n)! / ∏ (v_j n)!` is a factorial ratio, this is `F(N/2)`, with fractional
factorials read as Gamma values. For example OEIS A364174,
`(9n)!(5n/2)!(3n/2)! / ((5n)!(9n/2)!(3n)!(n/2)!)`, is `halfIndex [18,5,3] [10,9,6,1] n`.

| Theorem | Statement |
|---|---|
| `half_index_supercongruence` | Let `u`, `v` have the same sum and the same number of odd entries, let `p ≥ 5` be prime and `n, r ≥ 1`. If the values at `n p^r` and `n p^(r-1)` are natural numbers, they are congruent modulo `p^(3r)`. |
| `half_index_integral` | Under a finite, decidable condition on floor sums (two families of inequalities, one for even and one for odd indices), `halfIndex u v N` is a natural number for every `N`. |
| `half_index_main` | Both together: under that condition the values are natural numbers and `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for every prime `p ≥ 5`. |

The supercongruence needs no integrality assumption on the whole sequence, only on the two
values involved.

Instances, each one application of `half_index_main` with the hypotheses closed by `decide`:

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

For each of these a second theorem, `oeis_A3641xx_values`, proves that `a(1)` and `a(2)`
equal the OEIS data. Three more parents whose half-index variants have no OEIS entry of
their own are included as `half_index_A295460`, `half_index_A295465` and
`half_index_A295468`.

[`WRITEUP.md`](WRITEUP.md) has the exact hypotheses, a proof outline and the prior-work
notes in full.

## Checking it

You need [elan](https://lean-lang.org/install/). The Lean version (v4.27.0) and the Mathlib
revision are pinned in `lean-toolchain` and `lake-manifest.json`.

```
git clone https://github.com/umshahid/half-index-supercongruences
cd half-index-supercongruences
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` compiles `HalfIndex.lean`, which imports only Mathlib, and should print no
errors and no warnings. The last command prints the axioms behind each of the 31 theorems;
the expected output is in [`axioms.log`](axioms.log): `propext`, `Classical.choice` and
`Quot.sound` in every case. The file contains no `sorry`, `admit`, `native_decide` or added
axiom. The workflow in `.github/workflows/build.yml` runs these checks on every push.

What a successful build shows is that Lean accepts the proofs of the statements as written
in the file. It does not show that those statements are the right reading of the OEIS
entries. The only check of that is the `_values` theorems, which pin `a(1)` and `a(2)` to
the OEIS data. Comparator has not been run.

`src/general_check.py` is an independent numerical check in exact arithmetic (it needs
`mpmath`): closed forms against the Gamma definition, the two finite conditions,
integrality for `N < 300`, and the congruence on sample `(p, r, n)`.

## Prior work and credit

- **Peter Bala** stated the conjectures on the OEIS entries.
- **Ravi Andrew Bajaj and Alexander Burns** proved the half-index theorem on paper in
  [`rbajaj5/a183068-supercongruence`](https://github.com/rbajaj5/a183068-supercongruence)
  (August 2026, `related-results/BoberHalfIndexIntegralityTheorem.md`): odd-prime
  integrality, a 2-adic integrality condition, and the `p^(3r)` congruence, with a corollary
  for eleven parents. They label it a complete proof candidate that has not been
  independently reviewed. The congruence theorem here is theirs, formalized for arbitrary
  slope lists with a slightly weaker hypothesis. The integrality criterion here is a
  different argument from theirs: one finite check that covers every prime at once. Their
  odd-prime Landau argument and their 2-adic digit-sum formula are not formalized.
- **The method of the `p`-adic lemmas** follows an AI-generated Lean proof of the A364173
  statement in Epoch AI's OEIS Open results. No text from that proof is in this repository;
  `WRITEUP.md` says exactly what is shared and how that was measured.
- **Earlier Lean proofs of single sequences.** A364173 and A364176 have accepted proofs in
  the Epoch AI OEIS Open runs. A364178 has Lean proofs in
  [`Ahmedouyahya/bala-supercongruences`](https://github.com/Ahmedouyahya/bala-supercongruences)
  and [`quietofwinter/solved-conjectures`](https://github.com/quietofwinter/solved-conjectures).
- **Possibly new.** A364174 (parent A295442) and A364180 (parent A061164) are not in the
  Bajaj–Burns corollary, and no earlier proof of integrality for either was found in a
  search on 2026-12-01. That search was a few hours of web and repository lookups, so treat
  the claim as tentative. No earlier Lean proof of the general statement was found either.

Corrections and pointers to prior work are welcome: please open an issue.

## Layout

| Path | Content |
|---|---|
| `HalfIndex.lean` | the whole proof, 2,146 lines |
| `Axioms.lean`, `axioms.log` | `#print axioms` for every theorem, and its output |
| `WRITEUP.md` | statements, prior work, proof outline, how it was checked |
| `src/parts/` | the file in ten parts; `HalfIndex.lean` is their concatenation |
| `src/build.sh` | rebuilds `HalfIndex.lean` and `axioms.log` from the parts |
| `src/gen_instances.py`, `src/slopes.py` | generate the instance section from the slope lists |
| `src/general_check.py` | the numerical check described above |

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE). Copyright 2026 Umar Shahid.

AI-assisted (Claude, Anthropic).
