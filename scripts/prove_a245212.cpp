#include <bits/stdc++.h>
#include <gmp.h>
#include <gmpxx.h>
#include <omp.h>
using namespace std;

static_assert(sizeof(long) == 8, "Requires 64-bit long for GMP mpz_class(long) conversions");

using u64 = uint64_t;
using u128 = __uint128_t;

const long long INF_VAL = 1000000000000000LL; // 10^15 < 2^50
const int SIEVE_LIM = 1000000;
const u64 SCALE = (1ULL << 50);
const u64 TWO_SCALED = (2ULL << 50);
const u128 PE_CAP = ((u128)1 << 74); // Guarantees num<<50 + den - 1 < 2^125 < 2^128

vector<int> primes;

void init_primes(int lim) {
    vector<bool> isp(lim + 1, true);
    for (int i = 3; i <= lim; i += 2) if (isp[i]) {
        primes.push_back(i);
        if (1LL * i * i <= lim)
            for (int j = i * i; j <= lim; j += 2 * i) isp[j] = false;
    }
}

bool is_prime_u64(u64 x) {
    if (x < 2) return false;
    if ((x & 1) == 0) return x == 2;
    for (u64 p : {3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (x == p) return true;
        if (x % p == 0) return false;
    }
    auto mul = [](u64 a, u64 b, u64 m) -> u64 { return (u64)((u128)a * b % m); };
    auto powmod = [&](u64 a, u64 d, u64 m) -> u64 {
        u64 r = 1;
        while (d) { if (d & 1) r = mul(r, a, m); a = mul(a, a, m); d >>= 1; }
        return r;
    };
    u64 d = x - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % x == 0) continue;
        u64 v = powmod(a, d, x);
        if (v == 1 || v == x - 1) continue;
        bool ok = false;
        for (int r = 1; r < s; ++r) {
            v = mul(v, v, x);
            if (v == x - 1) { ok = true; break; }
        }
        if (!ok) return false;
    }
    return true;
}

inline long long snap_prime_up(long long x) {
    if (x <= 3) return 3;
    if (x <= primes.back()) {
        auto it = lower_bound(primes.begin(), primes.end(), (int)x);
        return (long long)(*it);
    }
    if ((x & 1) == 0) ++x;
    return x;
}

inline long long snap_prime_dn(long long x) {
    if (x == INF_VAL) return INF_VAL;
    if (x < 3) return 1;
    if (x <= primes.back()) {
        auto it = upper_bound(primes.begin(), primes.end(), (int)x);
        return (long long)(*(it - 1));
    }
    if ((x & 1) == 0) --x;
    return x;
}

inline int v2_ll(long long x) {
    return __builtin_ctzll((unsigned long long)x);
}

inline u64 div_floor_scaled(u128 num, u128 den) {
    return (u64)((num << 50) / den);
}
inline u64 div_ceil_scaled(u128 num, u128 den) {
    u128 s = (num << 50);
    return (u64)((s + den - 1) / den);
}
inline u64 mul_floor_scaled(u64 a, u64 b) {
    return (u64)(((u128)a * (u128)b) >> 50);
}
inline u64 mul_ceil_scaled(u64 a, u64 b) {
    u128 prod = (u128)a * (u128)b;
    return (u64)((prod + (SCALE - 1)) >> 50);
}

u64 B_lo_u64(long long p, long long e) {
    if (e == INF_VAL) return 0;
    if (p == INF_VAL || p >= (1LL << 35) || e >= (1LL << 40)) {
        return div_floor_scaled(1, (u128)(e + 1));
    }
    u128 p_u = (u128)p;
    u128 pe_lim = PE_CAP / (p_u * p_u);
    u128 pe = 1;
    for (long long j = 0; j < e; ++j) {
        if (pe > pe_lim) break;
        pe *= p_u;
    }
    u128 num = pe * p_u - 1;
    u128 den = (u128)(e + 1) * pe * (u128)(p - 1);
    return div_floor_scaled(num, den);
}

u64 B_hi_u64(long long p, long long e) {
    if (e == INF_VAL) return 0;
    if (p == INF_VAL) return div_ceil_scaled(1, (u128)(e + 1));
    if (p >= (1LL << 35) || e >= (1LL << 40)) {
        return div_ceil_scaled((u128)p, (u128)(p - 1) * (u128)(e + 1));
    }
    u128 p_u = (u128)p;
    u128 pe_lim = PE_CAP / (p_u * p_u);
    u128 pe = 1;
    bool fits = true;
    for (long long j = 0; j < e; ++j) {
        if (pe > pe_lim) { fits = false; break; }
        pe *= p_u;
    }
    if (fits) {
        u128 num = pe * p_u - 1;
        u128 den = (u128)(e + 1) * pe * (u128)(p - 1);
        return div_ceil_scaled(num, den);
    }
    return div_ceil_scaled(p_u, (u128)(p - 1) * (u128)(e + 1));
}

mpq_class B_exact_mpz(const mpz_class& pz, long e) {
    mpz_class pe;
    mpz_pow_ui(pe.get_mpz_t(), pz.get_mpz_t(), (unsigned long)e);
    mpq_class res(pe * pz - 1, mpz_class(e + 1) * pe * (pz - 1));
    res.canonicalize();
    return res;
}

mpq_class B_exact(long long p, long long e) {
    return B_exact_mpz(mpz_class((long)p), (long)e);
}

mpq_class B_lower(long long p, long long e) {
    if (e == INF_VAL) return mpq_class(0);
    if (p == INF_VAL) return mpq_class(1, (long)(e + 1));
    if (e <= 30) return B_exact(p, e);
    mpz_class pz((long)p), p31;
    mpz_pow_ui(p31.get_mpz_t(), pz.get_mpz_t(), 31);
    mpq_class res(p31 * pz - 1, p31 * (pz - 1) * mpz_class((long)(e + 1)));
    res.canonicalize();
    return res;
}

mpq_class B_upper(long long p, long long e) {
    if (e == INF_VAL) return mpq_class(0);
    if (p == INF_VAL) return mpq_class(1, (long)(e + 1));
    if (e <= 30) return B_exact(p, e);
    mpq_class res(mpz_class((long)p), mpz_class((long)(p - 1)) * mpz_class((long)(e + 1)));
    res.canonicalize();
    return res;
}

struct Box {
    int r;
    int a_two;
    array<long long, 8> plo, phi;
    array<long long, 8> elo, ehi;
};

// Audited exact 2-adic valuation & mod-4 check (Theorem A):
bool check_2adic_exponents(const Box& b) {
    int r = b.r;
    int alpha = 0, odd_cnt = 0, min_beta = 0, exact_beta = 0;
    bool any_unfixed_odd_p = false;
    for (int i = 0; i < r; ++i) {
        if (b.elo[i] != b.ehi[i]) return true;
        long long e = b.elo[i];
        if (e & 1) {
            ++odd_cnt;
            alpha -= 1;
            if (b.plo[i] == b.phi[i]) {
                long long p = b.plo[i];
                if ((p & 3) == 3) {
                    int add = v2_ll(p + 1) - 1;
                    exact_beta += add;
                    min_beta += add;
                }
            } else {
                any_unfixed_odd_p = true;
            }
        } else {
            alpha += v2_ll(e + 2) - 1;
        }
    }
    int gamma = b.a_two + 1 + v2_ll(b.a_two + 1);
    if (alpha < 0) return false;
    if (!any_unfixed_odd_p) {
        int beta = exact_beta;
        int mn = min({alpha, beta, gamma});
        int cnt_mn = (alpha == mn) + (beta == mn) + (gamma == mn);
        if (cnt_mn == 1) return false;
        if (odd_cnt == 0) {
            long long csum = 0;
            for (int i = 0; i < r; ++i) csum += (b.elo[i] / 4);
            if (csum & 1) return false;
        }
    } else {
        if (alpha < min_beta && alpha < gamma) return false;
        if (gamma < alpha && gamma < min_beta) return false;
    }
    return true;
}

// Pure-integer fixed-point Q20 binary logarithm bounds (ZERO floating-point!).
// For every integer x >= 1:
//   log2_lo_q20(x) <= 2^20 * log2(x) <= log2_hi_q20(x).
// Computed via exact 40-bit fixed-point repeated squaring in u128 (max square < 2^82 << 2^128).
static constexpr int LOG2_SHIFT = 20;
static constexpr u64 LOG2_SCALE = (1ULL << LOG2_SHIFT);

inline u64 log2_lo_q20(u64 x) {
    if (x <= 1) return 0;
    int k = 63 - __builtin_clzll(x);
    if (x == (1ULL << k)) return ((u64)k) << LOG2_SHIFT;
    constexpr int FBITS = 40;
    constexpr u128 ONE = ((u128)1 << FBITS);
    constexpr u128 TWO = (ONE << 1);
    u128 y = (k <= FBITS) ? ((u128)x << (FBITS - k)) : ((u128)x >> (k - FBITS));
    u64 frac = 0;
    for (int b = 1; b <= LOG2_SHIFT; ++b) {
        y = (y * y) >> FBITS; // floor
        if (y >= TWO) {
            frac |= (1ULL << (LOG2_SHIFT - b));
            y >>= 1; // floor
        }
    }
    return (((u64)k) << LOG2_SHIFT) + frac;
}

inline u64 log2_hi_q20(u64 x) {
    if (x <= 1) return 0;
    int k = 63 - __builtin_clzll(x);
    if (x == (1ULL << k)) return ((u64)k) << LOG2_SHIFT;
    constexpr int FBITS = 40;
    constexpr u128 ONE = ((u128)1 << FBITS);
    constexpr u128 TWO = (ONE << 1);
    constexpr u128 MASK = ONE - 1;
    u128 y;
    if (k <= FBITS) {
        y = ((u128)x << (FBITS - k));
    } else {
        int sh = k - FBITS;
        y = ((u128)x + (((u128)1 << sh) - 1)) >> sh; // ceil
    }
    if (y >= TWO) return (((u64)(k + 1)) << LOG2_SHIFT);
    u64 frac = 0;
    for (int b = 1; b <= LOG2_SHIFT; ++b) {
        y = (y * y + MASK) >> FBITS; // ceil
        if (y >= TWO) {
            frac |= (1ULL << (LOG2_SHIFT - b));
            y = (y + 1) >> 1; // ceil
            if (y >= TWO) {
                frac += (1ULL << (LOG2_SHIFT - b));
                return (((u64)k) << LOG2_SHIFT) + frac;
            }
        }
    }
    return (((u64)k) << LOG2_SHIFT) + frac + 1;
}

// Theorem E (Inductive Prime-Power Dominance Bound):
// Valid whenever NO solution exists for (a_two, r - 1) (which holds by induction on r, base r=1 by Theorem B!).
// For every i in 0..r-1: M_i = n / p_i^{e_i} satisfies A(M_i) + B(M_i) != 2, so
//   p_i^{e_i - 1} < g(M_i) < 2 M_i tau(M_i) = 2^{a+1} (a+1) prod_{j != i} (e_j + 1) p_j^{e_j}.
// Uses 100% pure-integer Q20 directed log2 bounds in u128 (ZERO floating-point!).
bool apply_dominance_bounds(Box& b, bool inductive_r_minus_1_empty) {
    if (!inductive_r_minus_1_empty || b.r < 2) return true;
    int r = b.r;
    int inf_cnt = 0, inf_idx = -1;
    for (int i = 0; i < r; ++i) {
        if (b.phi[i] == INF_VAL || b.ehi[i] == INF_VAL) {
            ++inf_cnt;
            inf_idx = i;
        }
    }
    if (inf_cnt >= 2) return true;

    const u128 base_log2 = (((u128)(b.a_two + 1)) << LOG2_SHIFT) + (u128)log2_hi_q20((u64)(b.a_two + 1));
    bool changed = true;
    int passes = 0;
    while (changed && passes < 6) {
        changed = false;
        ++passes;
        for (int i = 0; i < r; ++i) {
            if (inf_cnt == 1 && inf_idx != i) continue;
            // All j != i have finite phi[j] and ehi[j].
            // Upper bound on 2^20 * log2(2^{a+1} (a+1) prod_{j!=i} (ehi[j]+1) * phi[j]^ehi[j]):
            u128 rhs = base_log2;
            bool overflow_risk = false;
            for (int j = 0; j < r; ++j) {
                if (j == i) continue;
                if (b.ehi[j] > 100000000000000LL) { overflow_risk = true; break; }
                rhs += (u128)log2_hi_q20((u64)(b.ehi[j] + 1))
                     + (u128)b.ehi[j] * (u128)log2_hi_q20((u64)b.phi[j]);
            }
            if (overflow_risk) continue;
            // Lower bound on 2^20 * log2(plo[i]):
            u128 denom = (u128)log2_lo_q20((u64)b.plo[i]);
            // Since (e_i - 1) * denom < rhs strictly, e_i <= 1 + floor(rhs / denom); +1 extra safety margin:
            u128 e_cap_u = 2 + (rhs / denom);
            if (e_cap_u < (u128)(INF_VAL - 10)) {
                long long e_cap = (long long)e_cap_u;
                if (e_cap < b.ehi[i]) {
                    b.ehi[i] = e_cap;
                    changed = true;
                    if (inf_cnt == 1 && inf_idx == i && b.phi[i] != INF_VAL) {
                        inf_cnt = 0;
                        inf_idx = -1;
                    }
                    if (b.elo[i] > b.ehi[i]) return false;
                }
            }
        }
    }
    return true;
}

bool clamp_phi_archimedean(Box& b, u64 A0_hi, u64 B0_hi) {
    int r = b.r;
    bool any_inf = false;
    for (int m = 0; m < r; ++m) if (b.phi[m] == INF_VAL) { any_inf = true; break; }
    if (!any_inf) return true;
    u64 a_fac[8], b_fac[8];
    for (int i = 0; i < r; ++i) {
        u64 blo = B_lo_u64(b.phi[i], b.ehi[i]);
        u64 thi = (blo >= SCALE) ? 0 : (SCALE - blo);
        u64 pm1 = (u64)(b.plo[i] - 1);
        a_fac[i] = SCALE + (u64)((thi + pm1 - 1) / pm1);
        b_fac[i] = B_hi_u64(b.plo[i], b.elo[i]);
    }
    for (int m = 0; m < r; ++m) {
        if (b.phi[m] != INF_VAL) continue;
        u64 a_oth = A0_hi, b_oth = B0_hi;
        for (int i = 0; i < r; ++i) {
            if (i == m) continue;
            a_oth = mul_ceil_scaled(a_oth, a_fac[i]);
            b_oth = mul_ceil_scaled(b_oth, b_fac[i]);
        }
        u64 b_div = (b_oth + (u64)b.elo[m]) / (u64)(b.elo[m] + 1);
        u64 S_up = a_oth + b_div;
        if (S_up < TWO_SCALED) {
            u64 gap = TWO_SCALED - S_up;
            u64 p_cap = (TWO_SCALED - 1) / gap;
            if (p_cap < (u64)INF_VAL) {
                long long pc = snap_prime_dn((long long)p_cap);
                if (pc < b.phi[m]) b.phi[m] = pc;
                if (b.plo[m] > b.phi[m]) return false;
            }
        }
    }
    return true;
}

// Theorem F + F+ (Exponential-Tail / Rational-Approximation Obstruction):
// 100% pure-integer Q20 directed log2 bounds in u128 + exact mpz_class cross-multiplication (ZERO floating-point!).
// Supports:
//  - All primes finite: any k >= 1 with finite ehi (unconditional), k=1 with INF ehi (unconditional),
//    k=2 with INF ehi (using Theorem E when ind_rm1_empty == true).
//  - One unbounded prime u (phi[u] == INF_VAL, elo[u] >= 3, all ehi finite, ind_rm1_empty == true):
//    puts u in L; uses (p_u-1)^2 * p_u^{-e_u} < plo[u]^{-(elo[u]-2)} for j=u, and Theorem E
//    log2(p_u) < log2(2 M_u tau(M_u))/(elo[u]-1) for j in L \ {u}, plus q_max R != 2 check.
bool pass_theorem_F(const Box& b, bool ind_rm1_empty) {
    int r = b.r;
    int inf_p_cnt = 0, u_inf = -1;
    for (int i = 0; i < r; ++i) {
        if (b.phi[i] == INF_VAL) { ++inf_p_cnt; u_inf = i; }
    }
    if (inf_p_cnt >= 2) return true;

    // --- CASE B: Exactly ONE unbounded prime u_inf (Theorem F+) ---
    if (inf_p_cnt == 1) {
        if (!ind_rm1_empty || b.elo[u_inf] < 3) return true;
        for (int i = 0; i < r; ++i) {
            if (b.ehi[i] == INF_VAL || b.ehi[i] > 100000000000000LL) return true;
        }
        // Check q_max R != 2 condition on u_inf (valid because all other indices in L are < u_inf)
        if (b.plo[u_inf] <= b.a_two + 1) return true;
        for (int i = 0; i < r; ++i) {
            if (b.plo[u_inf] <= b.ehi[i] + 1) return true;
        }
        // Exact Q20 upper bound on 2^20 * log2(p_{u_inf}) from Theorem E:
        u128 rhs_u = (((u128)(b.a_two + 1)) << LOG2_SHIFT) + (u128)log2_hi_q20((u64)(b.a_two + 1));
        for (int i = 0; i < r; ++i) {
            if (i == u_inf) continue;
            rhs_u += (u128)log2_hi_q20((u64)(b.ehi[i] + 1))
                   + (u128)b.ehi[i] * (u128)log2_hi_q20((u64)b.phi[i]);
        }
        u128 denom_u = (u128)(b.elo[u_inf] - 1);
        u128 log2_pmax_u = (rhs_u + denom_u - 1) / denom_u; // ceil

        int others[8], oc = 0;
        u128 tail_bits[8];
        for (int i = 0; i < r; ++i) {
            if (i == u_inf) { tail_bits[i] = 0; continue; }
            tail_bits[i] = (b.elo[i] >= 2) ? ((u128)b.elo[i] * (u128)log2_lo_q20((u64)b.plo[i])) : 0;
            if (i < u_inf && b.elo[i] >= 2) others[oc++] = i;
        }
        sort(others, others + oc, [&](int a, int c) { return tail_bits[a] > tail_bits[c]; });

        u128 u_eff_tail = (u128)(b.elo[u_inf] - 2) * (u128)log2_lo_q20((u64)b.plo[u_inf]);
        for (int m = 0; m <= oc; ++m) {
            int k = m + 1;
            bool in_L[8] = {};
            in_L[u_inf] = true;
            for (int t = 0; t < m; ++t) in_L[others[t]] = true;

            u128 log2_D_no_u = (((u128)b.a_two) << LOG2_SHIFT)
                             + (u128)log2_hi_q20((u64)(b.a_two + 1))
                             + (u128)log2_hi_q20((u64)(b.ehi[u_inf] + 1));
            for (int i = 0; i < r; ++i) {
                if (i == u_inf) continue;
                if (in_L[i]) {
                    log2_D_no_u += 2 * (u128)log2_hi_q20((u64)(b.phi[i] - 1))
                                 + (u128)log2_hi_q20((u64)(b.ehi[i] + 1));
                } else {
                    log2_D_no_u += (u128)log2_hi_q20((u64)(b.ehi[i] + 1))
                                 + (u128)b.ehi[i] * (u128)log2_hi_q20((u64)b.phi[i]);
                }
            }
            u128 margin = (u128)log2_hi_q20((u64)k) + ((u128)4 << LOG2_SHIFT);
            if (u_eff_tail <= log2_D_no_u + margin) continue;
            bool all_ok = true;
            for (int t = 0; t < m; ++t) {
                int j = others[t];
                if (tail_bits[j] <= log2_D_no_u + 2 * log2_pmax_u + margin) { all_ok = false; break; }
            }
            if (all_ok) return false; // PROVEN EMPTY BY THEOREM F+!
        }
        return true;
    }

    // --- CASE A: All primes finite (Theorem F) ---
    int ord[8];
    u128 tail_bits[8];
    for (int i = 0; i < r; ++i) {
        ord[i] = i;
        tail_bits[i] = (b.elo[i] >= 2) ? ((u128)b.elo[i] * (u128)log2_lo_q20((u64)b.plo[i])) : 0;
    }
    sort(ord, ord + r, [&](int a, int c) { return tail_bits[a] > tail_bits[c]; });

    for (int k = 1; k <= r; ++k) {
        int last_idx = ord[k - 1];
        if (b.elo[last_idx] < 2 || tail_bits[last_idx] < ((u128)12 << LOG2_SHIFT)) break;

        bool ok_F = true;
        for (int idx = k; idx < r; ++idx) {
            if (b.ehi[ord[idx]] == INF_VAL || b.ehi[ord[idx]] > 100000000000000LL) { ok_F = false; break; }
        }
        if (!ok_F) continue;

        bool any_inf_L = false;
        for (int idx = 0; idx < k; ++idx) {
            if (b.ehi[ord[idx]] == INF_VAL) any_inf_L = true;
        }
        if (any_inf_L && k >= 3) continue;
        if (any_inf_L && k == 2 && !ind_rm1_empty) continue;

        u128 log2_Mtau = (((u128)b.a_two) << LOG2_SHIFT) + (u128)log2_hi_q20((u64)(b.a_two + 1));
        for (int idx = k; idx < r; ++idx) {
            int i = ord[idx];
            log2_Mtau += (u128)log2_hi_q20((u64)(b.ehi[i] + 1))
                       + (u128)b.ehi[i] * (u128)log2_hi_q20((u64)b.phi[i]);
        }

        u128 min_tail = tail_bits[ord[0]];
        for (int idx = 1; idx < k; ++idx) {
            if (tail_bits[ord[idx]] < min_tail) min_tail = tail_bits[ord[idx]];
        }

        bool cond2 = false;
        if (!any_inf_L || k == 1) {
            u128 log2_D = log2_Mtau;
            for (int idx = 0; idx < k; ++idx) {
                int j = ord[idx];
                u64 ej_for_D = (k == 1 && b.ehi[j] == INF_VAL) ? (u64)(b.elo[j] + 1) : (u64)(b.ehi[j] + 1);
                log2_D += 2 * (u128)log2_hi_q20((u64)(b.phi[j] - 1)) + (u128)log2_hi_q20(ej_for_D);
            }
            if (min_tail > log2_D + (u128)log2_hi_q20((u64)k) + ((u128)2 << LOG2_SHIFT)) cond2 = true;
        } else {
            int j0 = ord[0], j1 = ord[1];
            u128 log2_K = ((u128)1 << LOG2_SHIFT) + log2_Mtau
                        + 2 * (u128)log2_hi_q20((u64)(b.phi[j0] - 1))
                        + 2 * (u128)log2_hi_q20((u64)(b.phi[j1] - 1));
            u128 C_M_q20 = ((u128)1 << LOG2_SHIFT) + log2_Mtau
                         + (u128)log2_hi_q20((u64)max(b.phi[j0], b.phi[j1]));
            u128 C_M_hi = (C_M_q20 + (LOG2_SCALE - 1)) >> LOG2_SHIFT;
            u128 T0_hi = (min_tail + (LOG2_SCALE - 1)) >> LOG2_SHIFT;
            if (C_M_hi < ((u128)1 << 58) && T0_hi < ((u128)1 << 58)) {
                u64 cm = (u64)C_M_hi;
                u64 t0 = (u64)T0_hi;
                u128 log2_poly = (u128)log2_hi_q20(1 + t0) + (u128)log2_hi_q20(1 + cm + 2 * t0);
                if (min_tail > log2_K + log2_poly + ((u128)2 << LOG2_SHIFT)) cond2 = true;
            }
        }
        if (!cond2) continue;

        // Exact GMP cross-multiplication check for B(M) * p_j * prod_{i in L\{j}} B_tilde_i < 1:
        bool pos_E = true;
        for (int idx = 0; idx < k; ++idx) {
            int j = ord[idx];
            mpz_class num = (b.a_two > 0) ? mpz_class(2) : mpz_class(1);
            mpz_class den = mpz_class((long)(b.a_two + 1));
            num *= mpz_class((long)b.phi[j]);
            for (int i = 0; i < r; ++i) {
                if (i == j) continue;
                num *= mpz_class((long)b.plo[i]);
                den *= mpz_class((long)(b.plo[i] - 1));
                den *= mpz_class((long)(b.elo[i] + 1));
            }
            if (num >= den) { pos_E = false; break; }
        }
        bool r_ne_2_qmax = false;
        if (!pos_E) {
            int j_max = ord[0];
            for (int idx = 1; idx < k; ++idx) if (ord[idx] > j_max) j_max = ord[idx];
            r_ne_2_qmax = (b.plo[j_max] > b.a_two + 1);
            for (int i = 0; i < r && r_ne_2_qmax; ++i) {
                if (b.ehi[i] == INF_VAL || b.plo[j_max] <= b.ehi[i] + 1) r_ne_2_qmax = false;
            }
        }
        if (pos_E || r_ne_2_qmax) return false;
    }
    return true;
}

bool box_may_contain_2_gmp(const Box& b, const mpq_class& A0, const mpq_class& B0) {
    int r = b.r;
    array<mpq_class, 8> tlo, thi, inv_pmin, inv_pmax;
    array<bool, 8> strict_hi;
    for (int i = 0; i < r; ++i) {
        long long pmin = b.plo[i];
        long long pmax = b.phi[i];
        tlo[i] = 1 - B_upper(pmin, b.elo[i]);
        thi[i] = 1 - B_lower(pmax, b.ehi[i]);
        inv_pmin[i] = mpq_class(1, (long)(pmin - 1));
        inv_pmax[i] = (pmax == INF_VAL) ? mpq_class(0) : mpq_class(1, (long)(pmax - 1));
        strict_hi[i] = (b.ehi[i] == INF_VAL || b.phi[i] == INF_VAL);
    }

    mpq_class f_max(0), f_min(1000);
    bool achievable_ge2 = false;
    bool strict_gt2_min = true;
    int masks = 1 << r;
    for (int m = 0; m < masks; ++m) {
        mpq_class a_up(A0), b_up(B0), a_dn(A0), b_dn(B0);
        bool uses_strict_hi = false;
        for (int i = 0; i < r; ++i) {
            bool hi = (m >> i) & 1;
            const mpq_class& t = hi ? thi[i] : tlo[i];
            if (hi && strict_hi[i]) uses_strict_hi = true;
            a_up *= (1 + t * inv_pmin[i]);
            b_up *= (1 - t);
            a_dn *= (1 + t * inv_pmax[i]);
            b_dn *= (1 - t);
        }
        mpq_class val_up = a_up + b_up;
        mpq_class val_dn = a_dn + b_dn;
        if (val_up > f_max) f_max = val_up;
        if (val_dn < f_min) f_min = val_dn;
        if (val_up > 2 || (val_up == 2 && !uses_strict_hi)) achievable_ge2 = true;
        if (val_dn < 2 || (val_dn == 2 && !uses_strict_hi)) strict_gt2_min = false;
    }
    if (!achievable_ge2) return false;
    if (f_min > 2) return false;
    if (f_min == 2 && strict_gt2_min) return false;
    return true;
}

bool box_may_contain_2(const Box& b, const mpq_class& A0, const mpq_class& B0,
                       u64 A0_lo, u64 A0_hi, u64 B0_lo, u64 B0_hi) {
    if (!check_2adic_exponents(b)) return false;
    int r = b.r;
    array<u64, 8> tlo_dn, thi_up, pmin_m1, pmax_m1;
    for (int i = 0; i < r; ++i) {
        long long pmin = b.plo[i];
        long long pmax = b.phi[i];
        u64 bhi = B_hi_u64(pmin, b.elo[i]);
        u64 blo = B_lo_u64(pmax, b.ehi[i]);
        tlo_dn[i] = (bhi >= SCALE) ? 0 : (SCALE - bhi);
        thi_up[i] = (blo >= SCALE) ? 0 : (SCALE - blo);
        pmin_m1[i] = (u64)(pmin - 1);
        pmax_m1[i] = (pmax == INF_VAL) ? 0 : (u64)(pmax - 1);
    }

    // Hoist ALL divisions out of the 2^r vertex loop!
    u64 fa_up[8][2], fa_dn[8][2], fb[8][2];
    for (int i = 0; i < r; ++i) {
        u64 t0 = tlo_dn[i], t1 = thi_up[i];
        u64 pm1 = pmin_m1[i], qm1 = pmax_m1[i];
        fa_up[i][0] = SCALE + (u64)((t0 + pm1 - 1) / pm1);
        fa_up[i][1] = SCALE + (u64)((t1 + pm1 - 1) / pm1);
        fa_dn[i][0] = (qm1 == 0) ? SCALE : (SCALE + (t0 / qm1));
        fa_dn[i][1] = (qm1 == 0) ? SCALE : (SCALE + (t1 / qm1));
        fb[i][0] = SCALE - t0;
        fb[i][1] = SCALE - t1;
    }

    u64 f_max_u64 = 0, f_min_u64 = UINT64_MAX;
    int masks = 1 << r;
    for (int m = 0; m < masks; ++m) {
        u64 a_up = A0_hi, b_up = B0_hi;
        u64 a_dn = A0_lo, b_dn = B0_lo;
        for (int i = 0; i < r; ++i) {
            int bit = (m >> i) & 1;
            a_up = mul_ceil_scaled(a_up, fa_up[i][bit]);
            b_up = mul_ceil_scaled(b_up, fb[i][bit]);
            a_dn = mul_floor_scaled(a_dn, fa_dn[i][bit]);
            b_dn = mul_floor_scaled(b_dn, fb[i][bit]);
        }
        u64 v_up = a_up + b_up;
        u64 v_dn = a_dn + b_dn;
        if (v_up > f_max_u64) f_max_u64 = v_up;
        if (v_dn < f_min_u64) f_min_u64 = v_dn;
    }

    if (f_max_u64 < TWO_SCALED) return false;
    if (f_min_u64 > TWO_SCALED) return false;
    // Sound fast-path: if clearly straddling 2 with margin >> max ULP error (~100 ULPs), skip GMP!
    const u64 MARGIN = (1ULL << 16);
    if (f_max_u64 > TWO_SCALED + MARGIN && f_min_u64 < TWO_SCALED - MARGIN) return true;
    return box_may_contain_2_gmp(b, A0, B0);
}


// Exact division-free O(log e) computation of (g(q^e) mod m, sig(q^e) mod m) for any q >= 2, e >= 1, m <= 2^62:
inline pair<u64, u64> eval_gs_mod(u64 q, u64 e, u64 m) {
    u64 L = e + 1;
    int msb = 63 - __builtin_clzll(L);
    u64 cur_L = 1;
    u64 qm = q % m;
    u64 P = qm, S = 1 % m, G = 1 % m;
    for (int bit = msb - 1; bit >= 0; --bit) {
        u64 one_plus_P = (1 + P);
        if (one_plus_P >= m) one_plus_P -= m;
        u64 new_S = (u64)((u128)S * one_plus_P % m);
        u64 PS = (u64)((u128)P * S % m);
        u64 new_G = (u64)(((u128)G * one_plus_P + (u128)(cur_L % m) * PS) % m);
        u64 new_P = (u64)((u128)P * P % m);
        P = new_P; S = new_S; G = new_G; cur_L <<= 1;
        if ((L >> bit) & 1) {
            S += P; if (S >= m) S -= m;
            G = (u64)((G + (u128)((cur_L + 1) % m) * P) % m);
            P = (u64)((u128)P * qm % m);
            ++cur_L;
        }
    }
    return {G, S};
}

// Sound O(r log e) u64 pre-filter for fixed p_k:
// Every solution n = M * p_k^{e_k} with e_k >= elo_k satisfies g(M) == sig(M) * (p_k - 1) (mod p_k^s)
// for ANY 1 <= s <= elo_k. Uses largest s <= elo_k with p_k^s <= 2^62.
inline bool pass_mod_pk_filter(const Box& cur, int k) {
    u64 p = (u64)cur.plo[k];
    u64 elo = (u64)cur.elo[k];
    const u64 MOD_CAP = (1ULL << 62);
    u64 m = 1;
    for (u64 j = 0; j < elo; ++j) {
        if (m > MOD_CAP / p) break;
        m *= p;
    }
    if (m == 1) return true; // p > 2^62 (cannot happen since p < INF_VAL = 10^15)
    u64 gM = 1 % m, sM = 1 % m;
    if (cur.a_two > 0) {
        auto [g2, s2] = eval_gs_mod(2, (u64)cur.a_two, m);
        gM = g2; sM = s2;
    }
    for (int i = 0; i < cur.r; ++i) {
        if (i == k) continue;
        auto [gi, si] = eval_gs_mod((u64)cur.plo[i], (u64)cur.elo[i], m);
        gM = (u64)((u128)gM * gi % m);
        sM = (u64)((u128)sM * si % m);
    }
    u64 rhs = (u64)((u128)sM * ((p - 1) % m) % m);
    return gM == rhs;
}

int cmp_fe_2(const mpz_class& gM, const mpz_class& sM, const mpz_class& two_MtM,
             const mpz_class& p, long e) {
    mpz_class pe, pe1, pm1 = p - 1, sig_pe, g_pe;
    mpz_pow_ui(pe.get_mpz_t(), p.get_mpz_t(), (unsigned long)e);
    pe1 = pe * p;
    sig_pe = (pe1 - 1) / pm1;
    g_pe = ((e + 1) * pe1 - sig_pe) / pm1;
    mpz_class lhs = gM * g_pe + sM * sig_pe;
    mpz_class rhs = two_MtM * (e + 1) * pe;
    if (lhs > rhs) return 1;
    if (lhs < rhs) return -1;
    return 0;
}

void solve_one_exp_given_ApBp(int a_two, int r, int free_idx, const Box& b, const mpz_class& pz,
                              long long elo_k, long long ehi_k,
                              const mpq_class& Ap, const mpq_class& Bp, long long& sols) {
    mpq_class coeff = Ap / mpq_class(pz - 1) - Bp;
    mpq_class rhs = 2 - Ap - Bp;
    if (coeff == 0) {
        if (rhs == 0) {
            #pragma omp critical
            { printf("!!! DEGENERATE SOLUTION FAMILY (a=%d, r=%d, k=%d) !!!\n", a_two, r, free_idx); }
            #pragma omp atomic
            ++sols;
        }
        return;
    }
    mpq_class B_star = 1 - (rhs / coeff);
    if (B_star <= 0 || B_star >= 1) return;
    mpq_class e_min_q = (1 / B_star) - 1;
    mpq_class e_max_q = (mpq_class(pz, pz - 1) / B_star) - 1;
    if (e_max_q < (long)elo_k) return;
    if (ehi_k != INF_VAL && e_min_q > (long)ehi_k) return;

    B_star.canonicalize();
    mpz_class d_star = B_star.get_den();
    long vp_den = 0;
    while (d_star % pz == 0) { d_star /= pz; ++vp_den; }

    mpz_class lo_z = e_min_q.get_num() / e_min_q.get_den();
    if (lo_z < (long)elo_k) lo_z = (long)elo_k;
    mpz_class hi_z = (e_max_q.get_num() + e_max_q.get_den() - 1) / e_max_q.get_den();
    if (ehi_k != INF_VAL && hi_z > (long)ehi_k) hi_z = (long)ehi_k;
    if (vp_den < lo_z) return;
    if (hi_z > vp_den) hi_z = vp_den;
    if (lo_z > hi_z) return;

    if (!mpz_fits_slong_p(lo_z.get_mpz_t()) || !mpz_fits_slong_p(hi_z.get_mpz_t())) {
        fprintf(stderr, "ERROR: lo_z/hi_z does not fit in slong!\n");
        exit(2);
    }
    for (long e = lo_z.get_si(); e <= hi_z.get_si(); ++e) {
        if (B_exact_mpz(pz, e) == B_star) {
            #pragma omp critical
            {
                printf("!!! EXACT SOLUTION FOUND (a=%d, r=%d): 2^%d", a_two, r, a_two);
                for (int i = 0; i < r; ++i) {
                    if (i == free_idx) gmp_printf(" * %Zd^%ld", pz.get_mpz_t(), e);
                    else printf(" * %lld^%lld", b.plo[i], b.elo[i]);
                }
                printf(" !!!\n");
            }
            #pragma omp atomic
            ++sols;
        }
    }
}

// COMPLETELY solves any box where AT MOST ONE prime-power coordinate `k` (in 0..r-1) is unfixed!
void solve_one_free_coord_complete(const Box& cur, int k, const mpq_class& A0, const mpq_class& B0, bool ind_rm1_empty, long long& sols) {
    if (cur.plo[k] == cur.phi[k]) {
        if (!pass_mod_pk_filter(cur, k)) return;
    } else if (cur.phi[k] != INF_VAL && cur.phi[k] <= primes.back()) {
        auto it1 = lower_bound(primes.begin(), primes.end(), (int)cur.plo[k]);
        auto it2 = upper_bound(primes.begin(), primes.end(), (int)cur.phi[k]);
        if (it2 - it1 <= 2048) {
            for (auto it = it1; it != it2; ++it) {
                Box sub = cur;
                sub.plo[k] = *it;
                sub.phi[k] = *it;
                if (pass_mod_pk_filter(sub, k)) {
                    solve_one_free_coord_complete(sub, k, A0, B0, ind_rm1_empty, sols);
                }
            }
            return;
        }
    } else if (cur.phi[k] != INF_VAL && cur.phi[k] - cur.plo[k] <= 2000) {
        for (long long pv = cur.plo[k]; pv <= cur.phi[k]; pv += 2) {
            if (!is_prime_u64((u64)pv)) continue;
            Box sub = cur;
            sub.plo[k] = pv;
            sub.phi[k] = pv;
            if (pass_mod_pk_filter(sub, k)) {
                solve_one_free_coord_complete(sub, k, A0, B0, ind_rm1_empty, sols);
            }
        }
        return;
    }
    // Fast zero-GMP chunked Theorem F+ pre-filter on [elo[k], ehi[k]]:
    // Splits [elo[k], ehi[k]] into small geometric chunks [1,1], [2,2], [3,5], [6,11], ...
    // and shrinks [elo_eff, ehi_eff] to only the range that survives pass_theorem_F!
    long long elo_eff = cur.elo[k], ehi_eff = cur.ehi[k];
    if (cur.plo[k] != cur.phi[k] && elo_eff < ehi_eff) {
        static const long long CUTS[] = {1, 2, 5, 11, 23, 47, 95, 191, 383, 767, 1535, 3071, 6143, 12287, 24575, 49151, 98303, INF_VAL};
        long long new_lo = -1, new_hi = -1;
        long long seg_lo = elo_eff;
        for (long long cut : CUTS) {
            if (seg_lo > ehi_eff) break;
            if (cut < seg_lo) continue;
            long long seg_hi = min(ehi_eff, cut);
            Box sub = cur;
            sub.elo[k] = seg_lo;
            sub.ehi[k] = seg_hi;
            if (pass_theorem_F(sub, ind_rm1_empty)) {
                if (new_lo == -1) new_lo = seg_lo;
                new_hi = seg_hi;
            }
            if (seg_hi == ehi_eff) break;
            seg_lo = seg_hi + 1;
        }
        if (new_lo == -1) return; // ALL chunks proven empty with ZERO GMP!
        elo_eff = new_lo;
        ehi_eff = new_hi;
    }
    int r = cur.r;
    mpz_class gM(1), sM(1), MtM(1);
    if (cur.a_two > 0) {
        mpz_class p2a;
        mpz_ui_pow_ui(p2a.get_mpz_t(), 2, cur.a_two);
        sM = 2 * p2a - 1;
        gM = mpz_class(cur.a_two) * 2 * p2a + 1;
        MtM = mpz_class(cur.a_two + 1) * p2a;
    }
    for (int i = 0; i < r; ++i) {
        if (i == k) continue;
        mpz_class pz((long)cur.plo[i]);
        long e = (long)cur.elo[i];
        mpz_class pe, pe1, pm1 = pz - 1;
        mpz_pow_ui(pe.get_mpz_t(), pz.get_mpz_t(), (unsigned long)e);
        pe1 = pe * pz;
        mpz_class si = (pe1 - 1) / pm1;
        mpz_class gi = ((e + 1) * pe1 - si) / pm1;
        gM *= gi;
        sM *= si;
        MtM *= mpz_class(e + 1) * pe;
    }
    mpq_class Ap(gM, MtM), Bp(sM, MtM);
    Ap.canonicalize();
    Bp.canonicalize();
    if (Ap >= 2) return;

    if (cur.plo[k] == cur.phi[k]) {
        solve_one_exp_given_ApBp(cur.a_two, r, k, cur, mpz_class((long)cur.plo[k]),
                                 cur.elo[k], cur.ehi[k], Ap, Bp, sols);
        return;
    }

    if (Ap + Bp == 2) {
        mpq_class pq = 1 + Ap / Bp;
        pq.canonicalize();
        if (pq.get_den() == 1) {
            mpz_class pz = pq.get_num();
            if (pz >= (long)cur.plo[k] && (cur.phi[k] == INF_VAL || pz <= (long)cur.phi[k]) &&
                mpz_probab_prime_p(pz.get_mpz_t(), 25) > 0) {
                #pragma omp critical
                {
                    printf("!!! DEGENERATE-PREFIX SOLUTION (a=%d, r=%d) !!!\n", cur.a_two, r);
                }
                #pragma omp atomic
                ++sols;
            }
        }
        return;
    }

    mpq_class ratio = Bp / (2 - Ap);
    mpz_class e_lo_z = ratio.get_num() / ratio.get_den();
    if (e_lo_z < (long)elo_eff) e_lo_z = (long)elo_eff;

    mpz_class pmin_z((long)cur.plo[k]);
    mpz_class pw(1);
    long e_max_alg = 0;
    while (pw < gM) {
        pw *= pmin_z;
        ++e_max_alg;
    }
    long e_hi_l = e_max_alg;
    if (ehi_eff != INF_VAL && ehi_eff < e_hi_l) e_hi_l = (long)ehi_eff;
    if (e_lo_z > e_hi_l) return;
    long e_lo_l = e_lo_z.get_si();

    mpz_class two_MtM = 2 * MtM;
    mpz_class gM_m1 = gM - 1;

    for (long e = e_lo_l; e <= e_hi_l; ++e) {
        Box be = cur;
        be.elo[k] = e;
        be.ehi[k] = e;
        if (!check_2adic_exponents(be)) continue;
        if (!pass_theorem_F(be, ind_rm1_empty)) continue;

        if (e == 1) {
            mpq_class denom = 2 * (2 - Ap - Bp / 2);
            if (denom > 0) {
                mpq_class pq = (Ap + Bp) / denom;
                pq.canonicalize();
                if (pq.get_den() == 1) {
                    mpz_class pz = pq.get_num();
                    if (pz >= (long)cur.plo[k] && (cur.phi[k] == INF_VAL || pz <= (long)cur.phi[k]) &&
                        mpz_probab_prime_p(pz.get_mpz_t(), 25) > 0) {
                        #pragma omp critical
                        { printf("!!! 1-PRIME SOLUTION (a=%d, r=%d) !!!\n", cur.a_two, r); }
                        #pragma omp atomic
                        ++sols;
                    }
                }
            }
            continue;
        }
        if (e == 2) {
            mpq_class qa = 6 - 3 * Ap - Bp, qb = 2 * Ap + Bp, qc = Ap + Bp;
            if (qa > 0) {
                mpq_class disc = qb * qb + 4 * qa * qc;
                disc.canonicalize();
                mpz_class dn = disc.get_num(), dd = disc.get_den();
                if (mpz_perfect_square_p(dn.get_mpz_t()) && mpz_perfect_square_p(dd.get_mpz_t())) {
                    mpz_class sn, sd;
                    mpz_sqrt(sn.get_mpz_t(), dn.get_mpz_t());
                    mpz_sqrt(sd.get_mpz_t(), dd.get_mpz_t());
                    mpq_class pq = (qb + mpq_class(sn, sd)) / (2 * qa);
                    pq.canonicalize();
                    if (pq.get_den() == 1) {
                        mpz_class pz = pq.get_num();
                        if (pz >= (long)cur.plo[k] && (cur.phi[k] == INF_VAL || pz <= (long)cur.phi[k]) &&
                            mpz_probab_prime_p(pz.get_mpz_t(), 25) > 0) {
                            #pragma omp critical
                            { printf("!!! p^2 SOLUTION (a=%d, r=%d) !!!\n", cur.a_two, r); }
                            #pragma omp atomic
                            ++sols;
                        }
                    }
                }
            }
            continue;
        }

        mpq_class Se = Ap + Bp / mpq_class(e + 1);
        if (Se >= 2) continue;

        mpq_class arch_q = 2 / (2 - Se);
        mpz_class p_hi = (arch_q.get_num() + arch_q.get_den() - 1) / arch_q.get_den() - 1;
        mpz_class alg_cap;
        mpz_root(alg_cap.get_mpz_t(), gM_m1.get_mpz_t(), (unsigned long)(e - 1));
        if (alg_cap < p_hi) p_hi = alg_cap;
        if (cur.phi[k] != INF_VAL && mpz_class((long)cur.phi[k]) < p_hi)
            p_hi = mpz_class((long)cur.phi[k]);
        if (p_hi < pmin_z) continue;

        int c_lo = cmp_fe_2(gM, sM, two_MtM, pmin_z, e);
        if (c_lo < 0) continue;
        if (c_lo == 0) {
            if (mpz_probab_prime_p(pmin_z.get_mpz_t(), 25) > 0) {
                #pragma omp critical
                { printf("!!! EXACT SOLUTION (a=%d, r=%d) !!!\n", cur.a_two, r); }
                #pragma omp atomic
                ++sols;
            }
            continue;
        }
        if (p_hi == pmin_z) continue;

        int c_hi = cmp_fe_2(gM, sM, two_MtM, p_hi, e);
        if (c_hi > 0) continue;
        if (c_hi == 0) {
            if (mpz_probab_prime_p(p_hi.get_mpz_t(), 25) > 0) {
                #pragma omp critical
                { printf("!!! EXACT SOLUTION (a=%d, r=%d) !!!\n", cur.a_two, r); }
                #pragma omp atomic
                ++sols;
            }
            continue;
        }

        mpz_class lo = pmin_z, hi = p_hi;
        while (hi - lo > 1) {
            mpz_class mid = (lo + hi) >> 1;
            int cm = cmp_fe_2(gM, sM, two_MtM, mid, e);
            if (cm == 0) {
                if (mpz_probab_prime_p(mid.get_mpz_t(), 25) > 0) {
                    #pragma omp critical
                    { printf("!!! EXACT SOLUTION (a=%d, r=%d) !!!\n", cur.a_two, r); }
                    #pragma omp atomic
                    ++sols;
                }
                break;
            } else if (cm > 0) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
    }
}

pair<int,int> pick_branch(const Box& cur) {
    int r = cur.r;
    // Compute upper bound on B(n) in this box so sens_e reflects TRUE variation of A(n) + B(n)!
    double B_box = (cur.a_two > 0) ? (2.0 / (double)(cur.a_two + 1)) : 1.0;
    for (int i = 0; i < r; ++i) {
        double pmin = (double)cur.plo[i];
        B_box *= (pmin / (pmin - 1.0)) / (double)(cur.elo[i] + 1);
    }
    int best_i = -1, best_type = -1;
    double best_sens = -1.0;
    for (int i = 0; i < r; ++i) {
        long long pmin = cur.plo[i];
        long long pmax = cur.phi[i];
        if (cur.plo[i] != cur.phi[i]) {
            // Do not keep doubling an already-huge unbounded prime (>= 1e10) while other coordinates can be fixed!
            double sens_p = 2.0 * (1.0 / (double)(pmin - 1) - (pmax == INF_VAL ? 0.0 : 1.0 / (double)(pmax - 1)));
            if (pmax == INF_VAL && pmin >= 10000000000LL) sens_p *= 1e-30;
            else sens_p *= 1.25;
            if (sens_p > best_sens) { best_sens = sens_p; best_i = i; best_type = 0; }
        }
        if (cur.elo[i] != cur.ehi[i]) {
            double inv_elo = 1.0 / (double)(cur.elo[i] + 1);
            double inv_ehi = (cur.ehi[i] == INF_VAL) ? 0.0 : (1.0 / (double)(cur.ehi[i] + 1));
            double dB = inv_elo - inv_ehi;
            double rel_B = (cur.ehi[i] == INF_VAL) ? 1.0 : (1.0 - (double)(cur.elo[i] + 1) / (double)(cur.ehi[i] + 1));
            double sens_e = (2.0 * dB) / (double)(pmin - 1) + B_box * rel_B;
            if (sens_e > best_sens) { best_sens = sens_e; best_i = i; best_type = 1; }
        }
    }
    return {best_i, best_type};
}

void split_box(const Box& cur, int best_i, int best_type, Box& b1, Box& b2) {
    b1 = cur; b2 = cur;
    if (best_type == 0) {
        long long lo = cur.plo[best_i], hi = cur.phi[best_i];
        long long mid;
        if (hi == INF_VAL) {
            if (lo <= 19) mid = lo;
            else mid = lo * 2;
        } else {
            if (hi <= primes.back()) {
                auto it1 = lower_bound(primes.begin(), primes.end(), (int)lo);
                auto it2 = upper_bound(primes.begin(), primes.end(), (int)hi) - 1;
                mid = (long long)(*(it1 + (it2 - it1) / 2));
            } else {
                mid = lo + (hi - lo) / 2;
            }
        }
        if (mid >= INF_VAL - 2) {
            fprintf(stderr, "ERROR: prime split reached INF_VAL at mid=%lld\n", mid);
            exit(2);
        }
        b1.phi[best_i] = mid;
        b2.plo[best_i] = mid + 1;
    } else {
        long long lo = cur.elo[best_i], hi = cur.ehi[best_i];
        long long mid = (hi == INF_VAL) ? (lo < 4 ? lo : lo * 2) : (lo + (hi - lo) / 2);
        if (mid >= INF_VAL - 2) {
            fprintf(stderr, "ERROR: exponent split reached INF_VAL at mid=%lld cur: p=[%lld..%lld,%lld..%lld,%lld..%lld,%lld..%lld] e=[%lld..%lld,%lld..%lld,%lld..%lld,%lld..%lld]\n", mid, cur.plo[0],cur.phi[0],cur.plo[1],cur.phi[1],cur.plo[2],cur.phi[2],cur.plo[3],cur.phi[3], cur.elo[0],cur.ehi[0],cur.elo[1],cur.ehi[1],cur.elo[2],cur.ehi[2],cur.elo[3],cur.ehi[3]);
            exit(2);
        }
        b1.ehi[best_i] = mid;
        b2.elo[best_i] = mid + 1;
    }
}

bool normalize_box(Box& cur) {
    int r = cur.r;
    for (int i = 0; i < r; ++i) {
        cur.plo[i] = snap_prime_up(cur.plo[i]);
        cur.phi[i] = snap_prime_dn(cur.phi[i]);
        if (i > 0 && cur.plo[i] <= cur.plo[i - 1])
            cur.plo[i] = snap_prime_up(cur.plo[i - 1] + 2);
    }
    for (int i = r - 2; i >= 0; --i) {
        if (cur.phi[i + 1] != INF_VAL && (cur.phi[i] == INF_VAL || cur.phi[i] >= cur.phi[i + 1]))
            cur.phi[i] = snap_prime_dn(cur.phi[i + 1] - 2);
    }
    for (int i = 0; i < r; ++i) {
        if (cur.plo[i] > cur.phi[i] || cur.elo[i] > cur.ehi[i]) return false;
        if (cur.plo[i] == cur.phi[i] && cur.plo[i] > primes.back()) {
            if (!is_prime_u64((u64)cur.plo[i])) return false;
        }
    }
    return true;
}

// Returns: -2 if >=2 coordinates unfixed, -1 if ALL fixed (point), or k in 0..r-1 if ONLY coord k is unfixed
inline int find_single_free_coord(const Box& cur) {
    int free_idx = -1;
    for (int i = 0; i < cur.r; ++i) {
        if (cur.plo[i] != cur.phi[i] || cur.elo[i] != cur.ehi[i]) {
            if (free_idx != -1) return -2;
            free_idx = i;
        }
    }
    return free_idx;
}

void process_box(Box b, const mpq_class& A0, const mpq_class& B0,
                 u64 A0_lo, u64 A0_hi, u64 B0_lo, u64 B0_hi,
                 bool ind_rm1_empty, long long& nodes, long long& sols) {
    vector<Box> stk;
    stk.push_back(b);
    while (!stk.empty()) {
        Box cur = stk.back();
        stk.pop_back();
        ++nodes;

        if (!normalize_box(cur)) continue;
        int fc = find_single_free_coord(cur);
        if (fc >= 0 && cur.plo[fc] == cur.phi[fc] && !pass_mod_pk_filter(cur, fc)) continue;
        if (fc == -1 && !pass_mod_pk_filter(cur, 0)) continue;
        if (!clamp_phi_archimedean(cur, A0_hi, B0_hi)) continue;
            if (!apply_dominance_bounds(cur, ind_rm1_empty)) continue;
            if (!pass_theorem_F(cur, ind_rm1_empty)) continue;
        if (!box_may_contain_2(cur, A0, B0, A0_lo, A0_hi, B0_lo, B0_hi)) continue;
        if (fc >= 0) {
            solve_one_free_coord_complete(cur, fc, A0, B0, ind_rm1_empty, sols);
            continue;
        }
        if (fc == -1) {
            // Exact point: solve_one_free_coord_complete with k = 0 checks exact equality!
            solve_one_free_coord_complete(cur, 0, A0, B0, ind_rm1_empty, sols);
            continue;
        }

        auto [best_i, best_type] = pick_branch(cur);
        if (best_i == -1) continue;
        Box b1, b2;
        split_box(cur, best_i, best_type, b1, b2);
        stk.push_back(b2);
        stk.push_back(b1);
    }
}

void run_self_tests() {
    vector<long long> test_p = {2, 3, 5, 7, 101, 1000003, 1000000007LL, 1000000000039LL};
    vector<long long> test_e = {1, 2, 3, 10, 30, 31, 32, 60, 1000};
    for (long long p : test_p) {
        for (long long e : test_e) {
            if (p > 1000000 && e > 32) continue;
            mpq_class ex = B_exact(p, e);
            mpq_class lo = B_lower(p, e);
            mpq_class hi = B_upper(p, e);
            if (!(lo <= ex && ex <= hi)) {
                fprintf(stderr, "SELF-TEST FAIL GMP bounds at p=%lld, e=%lld\n", p, e);
                exit(3);
            }
            u64 lo_u = B_lo_u64(p, e);
            u64 hi_u = B_hi_u64(p, e);
            mpq_class lo_q(mpz_class((unsigned long)lo_u), mpz_class((unsigned long)SCALE));
            mpq_class hi_q(mpz_class((unsigned long)hi_u), mpz_class((unsigned long)SCALE));
            if (!(lo_q <= ex && ex <= hi_q)) {
                fprintf(stderr, "SELF-TEST FAIL u64 bounds at p=%lld, e=%lld\n", p, e);
                exit(3);
            }
        }
    }
    // Verify eval_gs_mod against exact GMP:
    for (u64 q : {2ULL, 3ULL, 5ULL, 7ULL, 19ULL, 101ULL}) {
        for (u64 e : {1ULL, 2ULL, 3ULL, 7ULL, 15ULL, 28ULL}) {
            mpz_class qz((unsigned long)q), pe;
            mpz_pow_ui(pe.get_mpz_t(), qz.get_mpz_t(), (unsigned long)e);
            mpz_class pe1 = pe * qz;
            mpz_class sig = (pe1 - 1) / (qz - 1);
            mpz_class g = ((e + 1) * pe1 - sig) / (qz - 1);
            for (u64 m : {3ULL, 9ULL, 27ULL, 125ULL, 1000000007ULL, 1000000000039ULL}) {
                auto [gm, sm] = eval_gs_mod(q, e, m);
                mpz_class mz((unsigned long)m);
                if (mpz_class((unsigned long)gm) != (g % mz) || mpz_class((unsigned long)sm) != (sig % mz)) {
                    fprintf(stderr, "SELF-TEST FAIL eval_gs_mod q=%llu e=%llu m=%llu\n", (unsigned long long)q, (unsigned long long)e, (unsigned long long)m);
                    exit(3);
                }
            }
        }
    }
    // Verify pure-integer Q20 log2 bounds against exact GMP integer powers: 2^{lo_s} <= x^{1024} <= 2^{hi_s}
    for (u64 x : {1ULL, 2ULL, 3ULL, 4ULL, 5ULL, 7ULL, 11ULL, 19ULL, 1000003ULL,
                  (1ULL << 40) - 1, (1ULL << 40) + 1, (1ULL << 45) - 1, (1ULL << 50) + 1}) {
        u64 lo20 = log2_lo_q20(x);
        u64 hi20 = log2_hi_q20(x);
        if (lo20 > hi20) {
            fprintf(stderr, "SELF-TEST FAIL log2 order x=%llu\n", (unsigned long long)x);
            exit(3);
        }
        unsigned long lo10 = (unsigned long)(lo20 >> 10);
        unsigned long hi10 = (unsigned long)((hi20 + 1023) >> 10);
        mpz_class xz((unsigned long)x), xp, p2_lo, p2_hi;
        mpz_pow_ui(xp.get_mpz_t(), xz.get_mpz_t(), 1024);
        mpz_ui_pow_ui(p2_lo.get_mpz_t(), 2, lo10);
        mpz_ui_pow_ui(p2_hi.get_mpz_t(), 2, hi10);
        if (!(p2_lo <= xp && xp <= p2_hi)) {
            fprintf(stderr, "SELF-TEST FAIL log2_q20 soundness x=%llu\n", (unsigned long long)x);
            exit(3);
        }
    }
    printf("Self-tests PASSED (exact directed rounding verified across all scales).\n");
    fflush(stdout);
}

long long solve_a_r(int a_two, int r, bool ind_rm1_empty, long long p0_lo = 3, long long p0_hi = INF_VAL) {
    auto t0 = chrono::steady_clock::now();
    mpq_class B0(1), A0(1);
    u64 A0_lo = SCALE, A0_hi = SCALE, B0_lo = SCALE, B0_hi = SCALE;
    if (a_two > 0) {
        mpz_class p2a;
        mpz_ui_pow_ui(p2a.get_mpz_t(), 2, a_two);
        B0 = mpq_class(2 * p2a - 1, mpz_class(a_two + 1) * p2a);
        B0.canonicalize();
        A0 = 2 - B0;
        A0.canonicalize();
        B0_lo = B_lo_u64(2, a_two);
        B0_hi = B_hi_u64(2, a_two);
        A0_lo = TWO_SCALED - B0_hi;
        A0_hi = TWO_SCALED - B0_lo;
    }

    Box root{};
    root.r = r;
    root.a_two = a_two;
    for (int i = 0; i < r; ++i) {
        root.plo[i] = (i == 0) ? p0_lo : (p0_lo + 2 * i);
        root.phi[i] = (i == 0) ? p0_hi : INF_VAL;
        root.elo[i] = 1;
        root.ehi[i] = INF_VAL;
    }

    vector<Box> frontier = {root};
    long long pre_nodes = 0, total_sols = 0;
    int flvl = 0;
    while (!frontier.empty() && frontier.size() < 1024 && flvl < 20) { ++flvl;
        vector<Box> nxt;
        bool did_split = false;
        for (auto cur : frontier) {
            ++pre_nodes;
            if (!normalize_box(cur)) continue;
            if (!clamp_phi_archimedean(cur, A0_hi, B0_hi)) continue;
            if (!apply_dominance_bounds(cur, ind_rm1_empty)) continue;
            if (!pass_theorem_F(cur, ind_rm1_empty)) continue;
            if (!box_may_contain_2(cur, A0, B0, A0_lo, A0_hi, B0_lo, B0_hi)) continue;

            int fc = find_single_free_coord(cur);
            if (fc >= 0) {
                solve_one_free_coord_complete(cur, fc, A0, B0, ind_rm1_empty, total_sols);
                continue;
            }
            if (fc == -1) {
                solve_one_free_coord_complete(cur, 0, A0, B0, ind_rm1_empty, total_sols);
                continue;
            }
            auto [best_i, best_type] = pick_branch(cur);
            if (best_i == -1) continue;
            did_split = true;
            Box b1, b2;
            split_box(cur, best_i, best_type, b1, b2);
            nxt.push_back(b1);
            nxt.push_back(b2);
        }
        frontier = move(nxt);
        if (!did_split) break;
    }

    long long par_nodes = 0;
    atomic<long long> done_boxes{0}, live_nodes{0};
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:par_nodes)
    for (size_t idx = 0; idx < frontier.size(); ++idx) {
        long long loc_nodes = 0;
        process_box(frontier[idx], A0, B0, A0_lo, A0_hi, B0_lo, B0_hi, ind_rm1_empty, loc_nodes, total_sols);
        par_nodes += loc_nodes;
        live_nodes += loc_nodes;
        long long d = ++done_boxes;
        if (frontier.size() >= 100 && (d % 200 == 0 || d == (long long)frontier.size())) {
            double dt_now = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (dt_now > 1.0) {
                printf("  [a=%d r=%d] progress %lld/%zu boxes | %.1fs | nodes=%lld\n",
                       a_two, r, d, frontier.size(), dt_now, live_nodes.load());
                fflush(stdout);
            }
        }
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("a=%d, r=%d (omega=%d, p0 in [%lld, %s]): COMPLETE in %.3f s | nodes=%lld | solutions=%lld\n",
           a_two, r, r + (a_two > 0 ? 1 : 0), p0_lo, (p0_hi == INF_VAL ? "inf" : to_string(p0_hi).c_str()),
           dt, pre_nodes + par_nodes, total_sols);
    fflush(stdout);
    return total_sols;
}

int main(int argc, char** argv) {
    omp_set_num_threads(4);
    init_primes(SIEVE_LIM);
    printf("Initialized %zu odd primes up to %d (4 threads).\n", primes.size(), SIEVE_LIM);
    run_self_tests();
    if (argc >= 3) {
        int a = atoi(argv[1]);
        int r = atoi(argv[2]);
        bool ind = (argc >= 4) ? (atoi(argv[3]) != 0) : false;
        long long p0_lo = (argc >= 5) ? atoll(argv[4]) : 3;
        long long p0_hi = (argc >= 6) ? atoll(argv[5]) : INF_VAL;
        long long sols = solve_a_r(a, r, ind, p0_lo, p0_hi);
        return (sols == 0) ? 0 : 10;
    }

    long long grand_sols = 0;
    printf("\n=== SUITE 1: ALL ODD n with omega(n) <= 4 (unconditional, all exponents) ===\n");
    bool prev_empty = false; // (a=0, r=0) corresponds to n=1 which IS a solution; never assume r=0 is empty!
    for (int r = 1; r <= 4; ++r) {
        long long s_cnt = solve_a_r(0, r, prev_empty);
        grand_sols += s_cnt;
        prev_empty = (s_cnt == 0);
    }

    printf("\n=== SUITE 2: ALL EVEN n with omega(n) = 3 (r=2), a=1..21 (ALL primes!) ===\n");
    for (int a = 1; a <= 21; ++a) {
        grand_sols += solve_a_r(a, 2, true);
    }

    printf("\n=== SUITE 3: EVEN n with omega(n) = 3 (r=2), p0 <= 19, a=22..37 ===\n");
    for (int a = 22; a <= 37; ++a) {
        grand_sols += solve_a_r(a, 2, true, 3, 19);
    }

    printf("\n=== SUITE 4: ALL EVEN n with omega(n) = 4 (r=3), a in {1..5, 7, 8} (ALL primes!) ===\n");
    for (int a : {1, 2, 3, 4, 5, 7, 8}) {
        grand_sols += solve_a_r(a, 3, true);
    }

    printf("\n=== SUITE 5: EVEN n with omega(n) = 4 (r=3), p0 = 5, a in {6, 9} (completes ALL p_min <= 5!) ===\n");
    for (int a : {6, 9}) {
        grand_sols += solve_a_r(a, 3, true, 5, 5);
    }

    printf("\n=== SUITE 6: EVEN n with omega(n) = 4 (r=3), p0 = 7, a in {9..13} ===\n");
    for (int a = 9; a <= 13; ++a) {
        grand_sols += solve_a_r(a, 3, true, 7, 7);
    }

    printf("\n====================================================================\n");
    printf("ALL SUITES COMPLETE | GRAND TOTAL NON-POWER-OF-2 SOLUTIONS = %lld\n", grand_sols);
    printf("====================================================================\n");
    return (grand_sols == 0) ? 0 : 10;
}
