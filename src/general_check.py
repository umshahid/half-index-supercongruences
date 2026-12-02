import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slopes import FAMILY
from fractions import Fraction
from math import factorial, lcm
from mpmath import mp, gamma, mpf

def tau(c): return c // 2 if c % 2 == 0 else c

def value(u, v, N):
    """exact value of the half-index quotient via the closed forms"""
    if N % 2 == 0:
        M = N // 2
        x = Fraction(1)
        for c in u: x *= factorial(c * M)
        for c in v: x /= factorial(c * M)
        return x
    k = (N - 1) // 2
    x = Fraction(1)
    for c in u: x *= factorial(tau(c) * N)
    for c in v: x /= factorial(tau(c) * N)
    for c in v:
        if c % 2: x *= factorial((c // 2) * N + k)
    for c in u:
        if c % 2: x /= factorial((c // 2) * N + k)
    e = sum(c for c in v if c % 2) - sum(c for c in u if c % 2)
    return x * Fraction(2) ** (e * N)

mp.dps = 250
for name, (u, v, parent, data, _formula) in FAMILY.items():
    assert sum(u) == sum(v), name
    ou = [c for c in u if c % 2]; ov = [c for c in v if c % 2]
    assert len(ou) == len(ov), name
    L = lcm(*(u + v))
    # the finite checks exactly as the Lean criterion states them
    even_ok = all(sum(K // (L // c) for c in v) <= sum(K // (L // c) for c in u) for K in range(L))
    def top(c, K): return K // (2 * L // c) if c % 2 == 0 else K // (L // c)
    odd_ok = all(sum(top(c, K) for c in v) + sum(K // (2 * L // c) for c in ou)
                 <= sum(top(c, K) for c in u) + sum(K // (2 * L // c) for c in ov) for K in range(2 * L))
    two_ok = sum(ou) <= sum(ov)
    # definition vs closed form, first terms vs OEIS, integrality, congruence
    for N in range(0, 10):
        g = mpf(1)
        for c in u: g *= gamma(mpf(c) * N / 2 + 1)
        for c in v: g /= gamma(mpf(c) * N / 2 + 1)
        ex = value(u, v, N)
        assert abs(g - mpf(ex.numerator) / ex.denominator) < mpf(10) ** (-40) * max(1, abs(g)), (name, N)
    vals = [value(u, v, N) for N in range(3)]
    if data: assert [int(x) for x in vals] == data, (name, vals)
    integ = all(value(u, v, N).denominator == 1 for N in range(0, 300))
    cong = True
    for p in [5, 7, 11]:
        for r in [1, 2]:
            for n in range(1, 6):
                if n * p ** r > 300: continue
                d = value(u, v, n * p ** r) - value(u, v, n * p ** (r - 1))
                cong &= (d.denominator == 1 and d.numerator % p ** (3 * r) == 0)
    print(f"{name} parent {parent}: u={u} v={v} L={L} a(1),a(2)={int(vals[1])},{int(vals[2])}  "
          f"even_check={even_ok} odd_check={odd_ok} two_power_ok={two_ok} integral(N<300)={integ} congruence={cong}")
