# Emits the instance part (src/parts/60_instances.lean and 70_axioms.lean): one theorem per
# sequence, plus checks of first values.
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slopes import FAMILY, EXTRA
from math import lcm

HERE = os.path.dirname(os.path.abspath(__file__))


def lst(l):
    return "[" + ", ".join(map(str, l)) + "]"


def tau(c):
    return c // 2 if c % 2 == 0 else c


def main_thm(thm, doc, U, V, L):
    return f'''{doc}
theorem {thm} :
    (∀ N, halfIndex {U} {V} N = (halfIndexNat {U} {V} N : ℝ)) ∧
      ∀ p n r : ℕ, Nat.Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
        halfIndexNat {U} {V} (n * p ^ r) ≡
          halfIndexNat {U} {V} (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  set_option maxRecDepth 100000 in
  exact half_index_main _ _ {L} (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
'''


def even_check(thm, U, V, val, indent="  "):
    i = indent
    return f'''{i}have h2 := HI.halfIndex_even_rel {U} {V} 1 _ ({thm}.1 2)
{i}generalize halfIndexNat {U} {V} 2 = m at h2 ⊢
{i}have hV : {val} * ((({V} : List ℕ).map fun c => c * 1).map Nat.factorial).prod =
{i}    ((({U} : List ℕ).map fun c => c * 1).map Nat.factorial).prod := by
{i}  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
{i}  norm_num [Nat.factorial]
{i}have hA : 0 < ((({V} : List ℕ).map fun c => c * 1).map Nat.factorial).prod :=
{i}  Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
{i}exact HI.cancel_one m {val} _ _ hA h2 hV
'''


out = ["\n/- ### The eleven half-index sequences A364173 to A364184\n\n"
       "Each is an instance of `half_index_main`; the hypotheses are closed by `decide`.\n"
       "`halfIndex u v n` is the Gamma quotient with numerator slopes `u/2` and denominator\n"
       "slopes `v/2`, so the lists below are the slopes of the parent sequence. -/\n"]
names = []
for name, (u, v, parent, data, formula) in FAMILY.items():
    L = lcm(*(u + v)); U, V = lst(u), lst(v)
    den = [tau(c) for c in v] + [c // 2 for c in u if c % 2]
    num = [tau(c) for c in u] + [c // 2 for c in v if c % 2]
    pd = sum(c for c in u if c % 2); pn = sum(c for c in v if c % 2)
    names.append(name)
    doc = (f"/-- OEIS {name}: `a(n) = {formula}`, the half-index variant of {parent}.\n"
           f"The values are natural numbers and satisfy Bala's supercongruence. -/")
    out.append(main_thm(f"oeis_{name}", doc, U, V, L))
    out.append(f'''/-- The definition agrees with the OEIS data for {name}: `a(1) = {data[1]}`, `a(2) = {data[2]}`. -/
theorem oeis_{name}_values :
    halfIndexNat {U} {V} 1 = {data[1]} ∧ halfIndexNat {U} {V} 2 = {data[2]} := by
  refine ⟨?_, ?_⟩
  · have h1 := HI.halfIndex_odd_rel {U} {V} (by decide) 0 _ (oeis_{name}.1 1)
    generalize halfIndexNat {U} {V} 1 = m at h1 ⊢
    have hden : ((({V}.map HI.tau).map fun c => c * (2*0+1)) ++
        ((({U}.filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = {lst(den)} := by decide
    have hnum : ((({U}.map HI.tau).map fun c => c * (2*0+1)) ++
        ((({V}.filter fun c => c % 2 = 1).map fun c => c / 2).map
          fun j => j * (2*0+1) + 0)) = {lst(num)} := by decide
    have hpd : ({U}.filter fun c => c % 2 = 1).sum * (2*0+1) = {pd} := by decide
    have hpn : ({V}.filter fun c => c % 2 = 1).sum * (2*0+1) = {pn} := by decide
    rewrite [hden, hnum, hpd, hpn] at h1
    have hV : {data[1]} * (({lst(den)} : List ℕ).map Nat.factorial).prod * 2^{pd} =
        (({lst(num)} : List ℕ).map Nat.factorial).prod * 2^{pn} := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num [Nat.factorial]
    have hA : 0 < (({lst(den)} : List ℕ).map Nat.factorial).prod :=
      Nat.pos_of_ne_zero (HI.prod_fact_ne_zero _)
    have hP : 0 < (2:ℕ)^{pd} := by norm_num
    exact HI.cancel_two m {data[1]} _ _ _ _ hA hP h1 hV
  · ''' + even_check(f"oeis_{name}", U, V, data[2], indent="    ").lstrip())

out.append("/- ### Three more parents from the Bajaj-Burns half-index corollary\n\n"
           "Their half-index variants have no OEIS entry of their own; the value at index 2 is\n"
           "checked against the first term of the parent sequence. -/\n")
xnames = []
for name, (u, v, a1, formula) in EXTRA.items():
    L = lcm(*(u + v)); U, V = lst(u), lst(v)
    xnames.append(name)
    doc = (f"/-- The half-index variant of OEIS {name}, whose terms are `{formula}`:\n"
           f"the values are natural numbers and satisfy the `p^(3r)` supercongruence. -/")
    out.append(main_thm(f"half_index_{name}", doc, U, V, L))
    out.append(f"/-- At index 2 the value is the first term of {name}: `{a1}`. -/\n"
               f"theorem half_index_{name}_value : halfIndexNat {U} {V} 2 = {a1} := by\n"
               + even_check(f"half_index_{name}", U, V, a1))

axioms = ("\n" + "\n".join(f"#print axioms oeis_{n}\n#print axioms oeis_{n}_values" for n in names)
          + "\n" + "\n".join(f"#print axioms half_index_{n}\n#print axioms half_index_{n}_value" for n in xnames)
          + "\n#print axioms half_index_supercongruence\n#print axioms half_index_integral\n"
            "#print axioms half_index_main\n")
io.open(os.path.join(HERE, "parts", "60_instances.lean"), "w", encoding="utf-8", newline="\n").write("\n".join(out))
io.open(os.path.join(HERE, "parts", "70_axioms.lean"), "w", encoding="utf-8", newline="\n").write(axioms)
print("instances:", len(names), "+", len(xnames))
