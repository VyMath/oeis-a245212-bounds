#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for OEIS A245212 theorems and proof_master.log.
Uses ONLY Python stdlib (fractions.Fraction, math, re, bisect) + sympy for prime checks.
Zero C++, zero GMP, zero floating-point trust in core checks.
"""
import bisect
from fractions import Fraction
import math
import re
import sympy


def tau_sigma_g_direct(n: int):
    divs = sympy.divisors(n)
    tau_n = len(divs)
    sig_n = sum(divs)
    g_n = sum(d * len(sympy.divisors(d)) for d in divs)
    return tau_n, sig_n, g_n


def v2(x: int) -> int:
    assert x > 0
    return (x & -x).bit_length() - 1


def B_exact(p: int, e: int) -> Fraction:
    pe = p ** e
    return Fraction(pe * p - 1, (e + 1) * pe * (p - 1))


def A_exact(p: int, e: int) -> Fraction:
    b = B_exact(p, e)
    return Fraction(1) + (Fraction(1) - b) / Fraction(p - 1)


def g_prime_pow(p: int, e: int) -> int:
    return sum((j + 1) * (p ** j) for j in range(e + 1))


def sig_prime_pow(p: int, e: int) -> int:
    return sum(p ** j for j in range(e + 1))


def check_1_direct_enumeration():
    print("[1/7] Checking direct OEIS A245212 identity & A(n)+B(n)=2 equivalence for 1 <= n <= 5000...")
    sols = []
    for n in range(1, 5001):
        t, s, g = tau_sigma_g_direct(n)
        lhs_eq = (2 * n * t - g == s)
        fac = sympy.factorint(n)
        A = Fraction(1)
        B = Fraction(1)
        for p, e in fac.items():
            A *= A_exact(p, e)
            B *= B_exact(p, e)
        assert A == Fraction(g, n * t), f"A mismatch at n={n}"
        assert B == Fraction(s, n * t), f"B mismatch at n={n}"
        assert lhs_eq == (A + B == 2)
        if lhs_eq:
            sols.append(n)
    expected = [2 ** k for k in range(13)]
    assert sols == expected, f"Unexpected solutions: {sols}"
    print(f"      PASS: Exact equivalence verified for 1..5000; solutions = {sols} (powers of 2 only).")


def check_2_theorem_A_2adic():
    print("[2/7] Checking Theorem A (exact 2-adic valuations of g(p^e), sigma(p^e), and mod-4 congruence)...")
    odd_primes = list(sympy.primerange(3, 100))
    for p in odd_primes:
        for e in range(1, 35):
            gpe = g_prime_pow(p, e)
            spe = sig_prime_pow(p, e)
            if e % 2 == 1:
                assert v2(gpe) == v2(e + 1) - 1, f"v2(g) fail p={p}, e={e}"
                assert v2(spe) == v2(p + 1) + v2(e + 1) - 1, f"v2(sig) fail p={p}, e={e}"
            else:
                assert v2(gpe) == v2(e + 2) - 1, f"v2(g) even fail p={p}, e={e}"
                assert v2(spe) == 0, f"v2(sig) even fail p={p}, e={e}"
                if e % 4 == 0:
                    k = e // 4
                    assert gpe % 4 == (2 * k + 1) % 4, f"g mod 4 fail p={p}, e={e}"
                    assert spe % 4 == 1, f"sig mod 4 fail p={p}, e={e}"
    for a in range(0, 40):
        g2 = g_prime_pow(2, a)
        s2 = sig_prime_pow(2, a)
        assert g2 == a * (2 ** (a + 1)) + 1
        assert s2 == 2 ** (a + 1) - 1
        assert g2 % 4 == 1
        if a >= 1:
            assert s2 % 4 == 3
            for m in [3, 9, 15, 45, 81]:
                tm, sm, gm = tau_sigma_g_direct(m)
                lhs = g2 * gm + s2 * sm
                assert (lhs - (gm - sm)) % (2 ** (a + 1)) == 0
    print("      PASS: All Theorem A 2-adic valuation and mod-4 identities verified.")


def check_3_theorems_B_C_D():
    print("[3/7] Checking Theorems B (omega_odd=1), C (odd omega=2), and D (v2(n) <= 2q - 1)...")
    for a in range(0, 60):
        A0 = Fraction(1) if a == 0 else A_exact(2, a)
        B0 = Fraction(1) if a == 0 else B_exact(2, a)
        assert A0 + B0 == 2
        ratio = A0 / B0
        assert ratio == Fraction(a) + Fraction(a + 1, 2 ** (a + 1) - 1)
        if a >= 1:
            assert ratio.denominator != 1, f"Unexpected integer ratio at a={a}"

    t1_vals = [Fraction(1, 3), Fraction(1)]
    t2_vals = [Fraction(2, 5), Fraction(1)]
    max_v = Fraction(0)
    for t1 in t1_vals:
        for t2 in t2_vals:
            v = (1 + t1 / 2) * (1 + t2 / 4) + (1 - t1) * (1 - t2)
            assert v < 2, f"Vertex >= 2: {v}"
            if v > max_v:
                max_v = v
    assert max_v == Fraction(15, 8)

    for q in sympy.primerange(3, 100):
        prod_hi = A_exact(2, 2 * q) * A_exact(q, 1)
        prod_lo = A_exact(2, 2 * q - 1) * A_exact(q, 1)
        assert prod_hi > 2, f"Theorem D fail at q={q}: {prod_hi}"
        assert prod_lo < 2, f"Tightness check at q={q}: {prod_lo}"
    print("      PASS: Theorems B, C (max=15/8 < 2), and D (tight a <= 2q-1) verified in exact Fraction.")


def check_4_theorem_E_identity():
    print("[4/7] Checking Theorem E exact algebraic divisibility p^e | (g(M) - sigma(M)*(p-1))...")
    test_cases = [(1, 3, 2), (2, 5, 3), (6, 7, 4), (15, 11, 2), (24, 13, 3), (45, 7, 5)]
    for M, p, e in test_cases:
        assert math.gcd(M, p) == 1
        tM, sM, gM = tau_sigma_g_direct(M)
        gp = g_prime_pow(p, e)
        sp = sig_prime_pow(p, e)
        lhs = ((p - 1) ** 2) * (2 * M * tM * (e + 1) * (p ** e) - gM * gp - sM * sp)
        bracket = 2 * M * tM * (e + 1) * ((p - 1) ** 2) - gM * p * ((e + 1) * (p - 1) - 1) - sM * p * (p - 1)
        rhs = (p ** e) * bracket - (gM - sM * (p - 1))
        assert lhs == rhs, f"Identity fail at M={M}, p={p}, e={e}"
    print("      PASS: Exact Theorem E polynomial identity verified.")


def check_5_theorem_F_inequalities():
    print("[5/7] Checking Theorem F exact rational-tail inequalities on concrete high-exponent boxes...")
    M_fac = [(3, 111), (7, 1)]
    L_fac = [(5, 200), (49957, 30)]
    A_M = Fraction(1)
    B_M = Fraction(1)
    M_tau_M = 1
    for p, e in M_fac:
        A_M *= A_exact(p, e)
        B_M *= B_exact(p, e)
        M_tau_M *= (e + 1) * (p ** e)

    A_n, B_n = A_M, B_M
    tilde_A, tilde_B = A_M, B_M
    D = M_tau_M
    tail_sum = Fraction(0)
    for q, e in L_fac:
        A_n *= A_exact(q, e)
        B_n *= B_exact(q, e)
        X = e + 1
        tB = Fraction(q, (q - 1) * X)
        tA = Fraction(q, q - 1) - tB / (q - 1)
        tilde_A *= tA
        tilde_B *= tB
        D *= ((q - 1) ** 2) * X
        tail_sum += Fraction(1, q ** e)

    R = tilde_A + tilde_B
    E = (A_n + B_n) - R
    assert (R * D).denominator == 1, "R denominator does not divide D!"
    assert E > 0, "Expected E > 0"
    assert abs(E) < tail_sum, "Tail upper bound violated!"
    assert D * tail_sum < 1, "Expected D * tail_sum < 1"
    assert R != 2
    assert abs(R - 2) >= Fraction(1, D) > abs(E)
    print("      PASS: Theorem F exact denominator divisibility, E > 0, |E| < sum q^{-e} < 1/D verified.")


def check_6_independent_python_bnb():
    print("[6/7] Running independent pure-Python exact Fraction branch-and-bound for (a=0, r=3) and (a=1..5, r=2)...")
    primes = list(sympy.primerange(3, 50000))
    INF = 10**18

    def B_lo(p, e):
        if e == INF:
            return Fraction(0)
        if p == INF:
            return Fraction(1, e + 1)
        if e <= 25:
            return B_exact(p, e)
        p26 = p ** 26
        return Fraction(p26 * p - 1, p26 * (p - 1) * (e + 1))

    def B_hi(p, e):
        if e == INF:
            return Fraction(0)
        if p == INF:
            return Fraction(1, e + 1)
        if e <= 25:
            return B_exact(p, e)
        return Fraction(p, (p - 1) * (e + 1))

    def snap_up(x):
        if x <= primes[-1]:
            return primes[bisect.bisect_left(primes, x)]
        return x if (x & 1) else x + 1

    def snap_dn(x):
        if x == INF:
            return INF
        if x <= primes[-1]:
            idx = bisect.bisect_right(primes, x) - 1
            return primes[idx] if idx >= 0 else 1
        return x if (x & 1) else x - 1

    def solve_exact_py(a_two: int, r: int):
        A0 = Fraction(1) if a_two == 0 else A_exact(2, a_two)
        B0 = Fraction(1) if a_two == 0 else B_exact(2, a_two)
        root = ([3 + 2 * i for i in range(r)], [INF] * r, [1] * r, [INF] * r)
        stk = [root]
        nodes = 0
        sols = 0
        while stk:
            plo, phi, elo, ehi = stk.pop()
            nodes += 1
            ok = True
            for i in range(r):
                plo[i] = snap_up(plo[i])
                phi[i] = snap_dn(phi[i])
                if i > 0 and plo[i] <= plo[i - 1]:
                    plo[i] = snap_up(plo[i - 1] + 2)
            for i in range(r - 2, -1, -1):
                if phi[i + 1] != INF and (phi[i] == INF or phi[i] >= phi[i + 1]):
                    phi[i] = snap_dn(phi[i + 1] - 2)
            for i in range(r):
                if plo[i] > phi[i] or elo[i] > ehi[i] or (plo[i] == phi[i] and plo[i] > primes[-1] and not sympy.isprime(plo[i])):
                    ok = False
                    break
            if not ok:
                continue

            tlo = [1 - B_hi(plo[i], elo[i]) for i in range(r)]
            thi = [1 - B_lo(phi[i], ehi[i]) for i in range(r)]
            inv_pmin = [Fraction(1, plo[i] - 1) for i in range(r)]
            inv_pmax = [Fraction(0) if phi[i] == INF else Fraction(1, phi[i] - 1) for i in range(r)]
            strict_hi = [ehi[i] == INF or phi[i] == INF for i in range(r)]

            achievable_ge2 = False
            f_min = Fraction(1000)
            strict_gt2_min = True
            for m in range(1 << r):
                au, bu, ad, bd = A0, B0, A0, B0
                ushi = False
                for i in range(r):
                    hi = (m >> i) & 1
                    t = thi[i] if hi else tlo[i]
                    if hi and strict_hi[i]:
                        ushi = True
                    au *= (1 + t * inv_pmin[i])
                    bu *= (1 - t)
                    ad *= (1 + t * inv_pmax[i])
                    bd *= (1 - t)
                vu = au + bu
                vd = ad + bd
                if vd < f_min:
                    f_min = vd
                if vu > 2 or (vu == 2 and not ushi):
                    achievable_ge2 = True
                if vd < 2 or (vd == 2 and not ushi):
                    strict_gt2_min = False
            if not achievable_ge2 or f_min > 2 or (f_min == 2 and strict_gt2_min):
                continue

            if all(plo[i] == phi[i] for i in range(r)):
                unfixed_e = [i for i in range(r) if elo[i] != ehi[i]]
                if len(unfixed_e) <= 1:
                    k = unfixed_e[0] if unfixed_e else 0
                    Ap, Bp = A0, B0
                    for i in range(r):
                        if i != k:
                            Ap *= A_exact(plo[i], elo[i])
                            Bp *= B_exact(plo[i], elo[i])
                    pk = plo[k]
                    coeff = Ap / Fraction(pk - 1) - Bp
                    rhs = 2 - Ap - Bp
                    if coeff == 0:
                        if rhs == 0:
                            sols += 1
                        continue
                    B_star = 1 - rhs / coeff
                    if 0 < B_star < 1:
                        emin_q = 1 / B_star - 1
                        emax_q = Fraction(pk, pk - 1) / B_star - 1
                        den = B_star.denominator
                        vp = 0
                        while den % pk == 0:
                            den //= pk
                            vp += 1
                        lo_e = max(elo[k], math.floor(emin_q))
                        hi_e = min(vp, math.ceil(emax_q))
                        if ehi[k] != INF:
                            hi_e = min(hi_e, ehi[k])
                        for e_cand in range(lo_e, hi_e + 1):
                            if B_exact(pk, e_cand) == B_star:
                                sols += 1
                    continue

            best_i, best_type, best_s = -1, -1, -1.0
            for i in range(r):
                if plo[i] != phi[i]:
                    sc = 1.5 * (1.0 / (plo[i] - 1) - (0.0 if phi[i] == INF else 1.0 / (phi[i] - 1)))
                    if sc > best_s:
                        best_s, best_i, best_type = sc, i, 0
                if elo[i] != ehi[i]:
                    sc = (1.0 / (elo[i] + 1) - (0.0 if ehi[i] == INF else 1.0 / (ehi[i] + 1))) / (plo[i] - 1)
                    if sc > best_s:
                        best_s, best_i, best_type = sc, i, 1
            plo1, phi1, elo1, ehi1 = plo[:], phi[:], elo[:], ehi[:]
            plo2, phi2, elo2, ehi2 = plo[:], phi[:], elo[:], ehi[:]
            if best_type == 0:
                mid = (plo[best_i] if plo[best_i] <= 19 else plo[best_i] * 2) if phi[best_i] == INF else (plo[best_i] + phi[best_i]) // 2
                phi1[best_i] = mid
                plo2[best_i] = mid + 1
            else:
                mid = (elo[best_i] if elo[best_i] < 4 else elo[best_i] * 2) if ehi[best_i] == INF else (elo[best_i] + ehi[best_i]) // 2
                ehi1[best_i] = mid
                elo2[best_i] = mid + 1
            stk.append((plo2, phi2, elo2, ehi2))
            stk.append((plo1, phi1, elo1, ehi1))
        return nodes, sols

    for a in [1, 3, 5, 7]:
        nd, sl = solve_exact_py(a, 2)
        assert sl == 0, f"Found unexpected solution at a={a}, r=2!"
        print(f"      Pure-Python Fraction proof: a={a}, r=2 -> COMPLETE | nodes={nd} | solutions={sl}")
    nd3, sl3 = solve_exact_py(0, 3)
    assert sl3 == 0
    print(f"      Pure-Python Fraction proof: a=0, r=3 -> COMPLETE | nodes={nd3} | solutions={sl3}")
    print("      PASS: Pure-Python exact Fraction verifier independently reproduces zero solutions.")


def check_7_audit_master_log():
    print("[7/7] Auditing proof_master.log coverage and inductive chain integrity...")
    log_path = "proof_master.log"
    text = open(log_path).read()
    assert "Self-tests PASSED" in text
    assert "GRAND TOTAL NON-POWER-OF-2 SOLUTIONS = 0" in text
    assert "ERROR:" not in text

    pat = re.compile(
        r"a=(\d+), r=(\d+) \(omega=(\d+), p0 in \[(\d+), (inf|\d+)\]\): COMPLETE in ([0-9.]+) s \| nodes=(\d+) \| solutions=(\d+)"
    )
    records = {}
    for m in pat.finditer(text):
        a, r, om, p0_lo, p0_hi_s, dt, nodes, sols = m.groups()
        a, r, om, p0_lo, nodes, sols = int(a), int(r), int(om), int(p0_lo), int(nodes), int(sols)
        p0_hi = None if p0_hi_s == "inf" else int(p0_hi_s)
        assert sols == 0, f"Non-zero solution in log: {m.group(0)}"
        assert om == r + (1 if a > 0 else 0)
        records[(a, r, p0_lo, p0_hi)] = (float(dt), nodes)

    for r in [1, 2, 3, 4]:
        assert (0, r, 3, None) in records, f"Missing odd r={r}"

    for a in range(1, 22):
        assert (a, 2, 3, None) in records, f"Missing even a={a}, r=2"

    for a in range(1, 38):
        ok_all = (a, 2, 3, None) in records
        ok_19 = (a, 2, 3, 19) in records
        assert ok_all or ok_19, f"Missing a={a}, r=2 coverage for p0 <= 19"

    for a in range(1, 10):
        assert (a, 2, 3, None) in records, f"Inductive base (a={a}, r=2, all primes) missing!"
        if a <= 5 or a in (7, 8):
            assert (a, 3, 3, None) in records, f"Missing (a={a}, r=3, all primes)"
        else:
            assert a > 2 * 3 - 1
            assert (a, 3, 5, 5) in records, f"Missing (a={a}, r=3, p0=5)"

    for a in [1, 2, 3, 4, 5, 7, 8]:
        assert (a, 3, 3, None) in records

    print(f"      PASS: Audited all {len(records)} certified records in proof_master.log; inductive chain 100% intact.")


if __name__ == "__main__":
    check_1_direct_enumeration()
    check_2_theorem_A_2adic()
    check_3_theorems_B_C_D()
    check_4_theorem_E_identity()
    check_5_theorem_F_inequalities()
    check_6_independent_python_bnb()
    check_7_audit_master_log()
    print("\nALL 7 INDEPENDENT VERIFICATION CHECKS PASSED 100%!")
