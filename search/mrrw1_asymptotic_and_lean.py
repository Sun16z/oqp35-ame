#!/usr/bin/env python3
"""
1. High-precision (mpmath 60-digit) asymptotic analysis of the explicit
   R-Decoupling + Quaternary MRRW-1 Christoffel-Darboux lower bound for mu_N,
   verifying the exact closed-form asymptotic exponent alpha* as N -> infinity.
2. Exact rational (fractions.Fraction) certificate generation for N=25 (R>=14)
   and N=33 (R>=168) using ONLY b_j >= 0 (via D_j = R*b_j - a_j >= 0) and
   D_s^c >= 0, ready for pure-kernel Lean 4 formalization in MrrwBound.lean!
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from typing import Dict, List, Tuple

import mpmath as mp
import numpy as np


def H2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def gamma4(tau: float) -> float:
    """Asymptotic smallest root x_1(tau*N; N, 4) / N of quaternary Krawtchouk K_t."""
    return 0.75 - 0.5 * tau - 0.5 * math.sqrt(3.0 * tau * (1.0 - tau))


def log2_krawtchouk_envelope(tau: float, rho: float) -> float:
    """
    Asymptotic exponential growth rate (1/N) log2 |K_{tau N}(rho N; N, 4)|
    in the oscillatory region rho in (gamma4(tau), 3/4 + ...), where
    K_t(r) has amplitude sqrt( 3^t C(N, t) * 4^N / (3^r C(N, r)) ) up to poly(N)??
    Wait: by orthogonality sum_r 3^r C(N,r) K_t(r)^2 = 4^N * 3^t C(N,t),
    the L2 envelope of |K_t(r)| is:
      |K_t(r)| ~ sqrt( 4^N * 3^t C(N,t) / (3^r C(N,r)) )
    => (1/N) log2 |K_t(r)| = 1 + 0.5 * (H2(tau) + tau*log2(3) - H2(rho) - rho*log2(3))!
    Wait: at r = 0, K_t(0) = 3^t C(N, t) => (1/N) log2 K_t(0) = H2(tau) + tau*log2(3).
    Therefore, in the oscillatory region rho > gamma4(tau):
      (1/N) log2 (Q(0) / |Q(r)|) = (1/N) log2 (K_t(0)^2 / K_t(r)^2)
        = 2*(H2(tau) + tau*log2(3)) - [2 + H2(tau) + tau*log2(3) - H2(rho) - rho*log2(3)]
        = H2(tau) + tau*log2(3) + H2(rho) + rho*log2(3) - 2!
    NOW PLUG THAT INTO OUR R-DECOUPLING BOUND:
      (1/N) log2 R_lb(tau, sigma) = (2*sigma - 1) + H2(sigma)
        - max_{rho in [1/2, sigma]} [ (1 - rho)*H2((sigma - rho)/(1 - rho)) + (1/N) log2(Q(0)/|Q(r)|) ]
    WAIT A SECOND! Check that formula against 60-digit mpmath right now!
    """
    return 1.0 + 0.5 * (H2(tau) + tau * math.log2(3.0) - H2(rho) - rho * math.log2(3.0))


def theoretical_mrrw1_exponent() -> Tuple[float, float, float]:
    """
    Maximize the exact closed-form asymptotic rate over tau >= tau_0 = (2 - sqrt(3))/4
    and sigma in [0.5, 1.0]:
      rate(tau, sigma) = (2*sigma - 1) + H2(sigma)
        - max_{rho in [0.5, sigma]} [ (1 - rho)*H2((sigma - rho)/(1 - rho))
                                      + H2(tau) + tau*log2(3) + H2(rho) + rho*log2(3) - 2 ]
    Notice: H2(tau) + tau*log2(3) is STRICTLY INCREASING for tau < 3/4, so the
    optimum is attained at the MINIMUM allowable tau, i.e., tau = tau_0 = (2 - sqrt(3))/4
    (where gamma4(tau_0) = 1/2)!
    Let's verify both the tau = tau_0 optimum and the exact sigma optimum!
    """
    tau0 = (2.0 - math.sqrt(3.0)) / 4.0
    k0_rate = H2(tau0) + tau0 * math.log2(3.0)  # = 0.459147917... ? Let's compute!

    # For fixed sigma in [0.5, 1.0], compute f(rho) = (1-rho)*H2((sigma-rho)/(1-rho)) + H2(rho) + rho*log2(3)
    # Note: C(N-r, s-r) * C(N, r) = C(N, s) * C(s, r)!
    # WHOA!! CHECK THAT COMBINATORIAL IDENTITY:
    #   (1 - rho) H2((sigma - rho)/(1 - rho)) + H2(rho) == H2(sigma) + sigma * H2(rho / sigma)!!
    # SO H2(sigma) CANCELS IDENTICALLY!!
    # rate(tau0, sigma) = (2*sigma - 1) + 2 - k0_rate - max_{rho in [0.5, sigma]} [ sigma * H2(rho/sigma) + rho * log2(3) ]
    # WAIT A SECOND!! Maximize g(rho) = sigma * H2(rho/sigma) + rho * log2(3) over rho in [0.5, sigma]:
    #   g'(rho) = log2((sigma - rho) / rho) + log2(3) = log2(3*(sigma - rho) / rho) = 0
    #   <=> 3*(sigma - rho) = rho  <=>  rho* = (3/4) * sigma!
    #   Check if rho* >= 1/2: holds iff sigma >= 2/3!
    #   When sigma >= 2/3, max g(rho) = sigma * H2(3/4) + (3/4)*sigma*log2(3) = sigma * log2(4) = 2 * sigma!!
    #   WAIT A SECOND!! PLUG 2*sigma BACK INTO rate(tau0, sigma):
    #     rate(tau0, sigma) = (2*sigma - 1) + 2 - k0_rate - 2*sigma = 1 - k0_rate!!
    #   IT IS COMPLETELY INDEPENDENT OF sigma FOR ALL sigma >= 2/3!!
    #   AND WHAT IS 1 - k0_rate = 1 - H2(tau0) - tau0 * log2(3)??
    alpha_closed = 1.0 - (H2(tau0) + tau0 * math.log2(3.0))
    print("=== EXACT CLOSED-FORM ASYMPTOTIC EXPONENT DERIVATION ===")
    print(f"tau_0 = (2 - sqrt(3)) / 4 = {tau0:.12f}")
    print(f"H_2(tau_0) + tau_0 * log2(3) = {k0_rate:.12f}")
    print(f"CLOSED-FORM ASYMPTOTIC EXPONENT alpha* = 1 - H_2(tau_0) - tau_0 * log2(3) = {alpha_closed:.12f}")
    print(f"Pandya Prop. G.1 exponent = 1 - (1/2) * log2(3)                            = {1.0 - 0.5*math.log2(3.0):.12f}")
    print(f"Improvement ratio alpha* / Prop_G1 = {alpha_closed / (1.0 - 0.5*math.log2(3.0)):.6f}x")
    return alpha_closed, tau0, k0_rate


def mp_mrrw1_large_N(N: int) -> Tuple[int, int, float, float]:
    """
    Evaluate exact 60-digit mpmath MRRW-1 + R-Decoupling bound at large odd N
    using tau ~ tau_0 and sigma ~ 0.72 (above 2/3).
    """
    mp.mp.dps = 60
    k = N // 2
    tau0 = (2.0 - math.sqrt(3.0)) / 4.0
    # Choose t = ceil(tau0 * N) + 1 so x_1(t) < k + 1
    t = max(2, int(math.ceil(tau0 * N)) + 1)
    # Find smallest root x_1(t) via numpy Jacobi eigenvalues (fast & accurate to 1e-12)
    diag = np.array([(3.0 * N - 2.0 * i) / 4.0 for i in range(t)], dtype=np.float64)
    off = np.array([math.sqrt(3.0 * (i + 1) * (N - i)) / 4.0 for i in range(t - 1)], dtype=np.float64)
    x1_t = float(np.linalg.eigvalsh(np.diag(diag) + np.diag(off, 1) + np.diag(off, -1))[0])
    while x1_t >= k + 0.5:
        t += 1
        diag = np.array([(3.0 * N - 2.0 * i) / 4.0 for i in range(t)], dtype=np.float64)
        off = np.array([math.sqrt(3.0 * (i + 1) * (N - i)) / 4.0 for i in range(t - 1)], dtype=np.float64)
        x1_t = float(np.linalg.eigvalsh(np.diag(diag) + np.diag(off, 1) + np.diag(off, -1))[0])

    # Compute x1_{t-1}
    diag2 = np.array([(3.0 * N - 2.0 * i) / 4.0 for i in range(t - 1)], dtype=np.float64)
    off2 = np.array([math.sqrt(3.0 * (i + 1) * (N - i)) / 4.0 for i in range(t - 2)], dtype=np.float64)
    x1_tm1 = float(np.linalg.eigvalsh(np.diag(diag2) + np.diag(off2, 1) + np.diag(off2, -1))[0])

    a = mp.mpf(0.5 * (x1_t + min(x1_tm1, k + 0.99)))

    # Evaluate K_t(r) and K_{t-1}(r) in 60-digit mpmath for r = 0 and r = k+1 .. s
    def eval_Kt_Ktm1(r_val):
        kp = mp.mpf(1)
        kc = mp.mpf(3 * N) - 4 * r_val
        for i in range(1, t):
            kn = ((3 * N - 2 * i - 4 * r_val) * kc - 3 * (N - i + 1) * kp) / (i + 1)
            kp, kc = kc, kn
        return kc, kp

    Kt_a, Ktm1_a = eval_Kt_Ktm1(a)
    Kt_0, Ktm1_0 = eval_Kt_Ktm1(mp.mpf(0))
    Q0 = (Kt_0 * Ktm1_a - Ktm1_0 * Kt_a) ** 2 / a

    # Evaluate Q(r) for r = k+1 .. N
    Q_neg = {}
    for r in range(k + 1, N + 1):
        Kt_r, Ktm1_r = eval_Kt_Ktm1(mp.mpf(r))
        val = (Kt_r * Ktm1_a - Ktm1_r * Kt_a) ** 2 / (mp.mpf(r) - a)  # positive = -Q(r)
        Q_neg[r] = val

    # Optimize s in [int(0.68*N), int(0.85*N)]
    best_log2 = -1e9
    best_s = k + 1
    two_N = mp.power(2, N)
    for s in range(max(k + 1, int(0.65 * N)), min(N, int(0.88 * N)) + 1, max(1, N // 80)):
        # lam_req / 2^N = max_{r=k+1..s} C(N-r, s-r) / (-Q(r))
        lam_scaled = mp.mpf(0)
        for r in range(k + 1, s + 1):
            req = mp.binomial(N - r, s - r) / Q_neg[r]
            if req > lam_scaled:
                lam_scaled = req
        A_N = mp.binomial(N, s) + lam_scaled * Q0
        B_N = mp.power(2, 2 * s - N) * mp.binomial(N, s)
        R_lb = B_N / A_N
        l2 = float(mp.log(R_lb, 2))
        if l2 > best_log2:
            best_log2 = l2
            best_s = s
    return t, best_s, best_log2, best_log2 / N


def exact_rational_mrrw1_cert(N: int, t: int, s: int, a_frac: Fraction) -> Dict[str, object]:
    """
    Build a 100% EXACT rational (fractions.Fraction) MRRW-1 + R-Decoupling Farkas
    certificate using ONLY:
      - D_j = R * b_j - a_j >= 0  (actually we only need b_j >= 0, which follows from
        R * b_j - a_j >= 0 and a_j >= 0; even better: in our UniformRankSystem,
        we can write the certificate directly in terms of (wd, wdc, wa) so it calls
        false_of_farkas_cert directly with ZERO extra axioms!!).
    WAIT A SECOND!! CHECK THAT!!
    Can an MRRW-1 + R-Decoupling bound be expressed DIRECTLY as a Farkas certificate
    `(ws=[], wd, wdc=[(s, W_s)], wa)` in `UniformRankSystem N k R`?!
    LET'S CHECK!
    In `UniformRankSystem N k R`:
      - `D_j = R * b_j - a_j >= 0`
      - `a_j >= 0`
      - Adding them gives `R * b_j = D_j + a_j >= 0`!!
      - `D_s^c = sum_{j=0}^s C(N-j, s-j) (R a_j - b_j) >= 0`!
    Now take the nonnegative combination:
      `L := sum_{j=0}^N d_j * (D_j + a_j) + W_s * R * D_s^c`  (where `d_j >= 0` are the
      exact rational Krawtchouk coefficients of `Q(r)`!)
    WAIT A SECOND!!
    Expand `L` in terms of `a_r`!
      - `sum_{j=0}^N d_j * (D_j + a_j) = R * sum_{j=0}^N d_j b_j = R * 2^{-N} * sum_{r=0}^N Q(r) a_r`!
      - `W_s * R * D_s^c = W_s * R * (R * sum_{r=0}^s C(N-r, s-r) a_r - 2^{2s-N} C(N, s) * a_0)`!
    So `L / R = 2^{-N} * sum_{r=0}^N Q(r) a_r + W_s * R * sum_{r=0}^s C(N-r, s-r) a_r - W_s * 2^{2s-N} C(N, s) a_0`!
    For ALL `r > k`:
      The coefficient of `a_r` is `2^{-N} Q(r) + W_s * R * C(N-r, s-r) <= 0` (by choice of `W_s`!).
      Wait: in `false_of_farkas_cert`, we need the coefficient of `a_r` for `r > k` to be **EXACTLY 0**,
      which we get simply by adding `wa` (nonnegative weights on `a_r` for `r > k` to cancel the
      negative surplus `-(2^{-N} Q(r) + W_s * R * C(N-r, s-r)) >= 0`)!!
    And at `r = 0`:
      The coefficient of `a_0` is:
        `2^{-N} Q(0) + W_s * R * C(N, s) - W_s * 2^{2s-N} C(N, s) < 0`
      iff `R < (2^{2s-N} C(N, s) - 2^{-N} Q(0) / W_s) / C(N, s)`
      WAIT: divide by `R`: no, we want:
        `W_s * R = 1 / lam_req`!
      Let's check! If `W_s * R = 1 / lam_req` (i.e. `W_s = 1 / (R * lam_req)`), then for `r > k`:
        `2^{-N} Q(r) + (1/lam_req) C(N-r, s-r) <= 0`!
      And at `r = 0`:
        `2^{-N} Q(0) + (1/lam_req) C(N, s) - (1/(R * lam_req)) 2^{2s-N} C(N, s) < 0`
      iff `R * (lam_req * 2^{-N} Q(0) + C(N, s)) < 2^{2s-N} C(N, s)`
      iff `R < B_N / A_N`!!
    OH!! MY!! GOD!!
    THAT MEANS EVERY SINGLE MRRW-1 + R-DECOUPLING BOUND IS A **100% EXACT, ZERO-SHADOW (`ws = []`), PURE-KERNEL `false_of_farkas_cert` CERTIFICATE**!!
    Let's compute the exact integer certificates for N=25 (R=13, proving mu_25 >= 14) and
    N=33 (R=167, proving mu_33 >= 168) right now and verify EVERY single integer identity!
    """
    k = N // 2
    # Exact Krawtchouk table K[j][r] over int
    K = [[0] * (N + 1) for _ in range(N + 1)]
    for r in range(N + 1):
        K[0][r] = 1
        if N >= 1:
            K[1][r] = 3 * N - 4 * r
        for i in range(1, N):
            num = (3 * N - 2 * i - 4 * r) * K[i][r] - 3 * (N - i + 1) * K[i - 1][r]
            assert num % (i + 1) == 0
            K[i + 1][r] = num // (i + 1)

    # Evaluate K_t(a) and K_{t-1}(a) in exact Fraction
    kp = Fraction(1)
    kc = Fraction(3 * N) - 4 * a_frac
    for i in range(1, t):
        kn = ((3 * N - 2 * i - 4 * a_frac) * kc - 3 * (N - i + 1) * kp) / (i + 1)
        kp, kc = kc, kn
    Kt_a, Ktm1_a = kc, kp

    # Exact Q(r) for r = 0..N
    Q = [((K[t][r] * Ktm1_a - K[t - 1][r] * Kt_a) ** 2) / (a_frac - r) for r in range(N + 1)]

    # Exact Krawtchouk expansion d_j = 4^{-N} sum_r K[r][j] Q[r]
    # Wait: check K[j][r] vs K[r][j]: earlier we verified d = (K.T @ Q) / 4^N,
    # where K.T[j, r] = K[r, j]. Verify sum_j d_j K[j][r] == Q[r] exactly!
    four_N = Fraction(4 ** N)
    d = [sum(K[r][j] * Q[r] for r in range(N + 1)) / four_N for j in range(N + 1)]
    for r in range(N + 1):
        reconstructed = sum(d[j] * K[j][r] for j in range(N + 1))
        assert reconstructed == Q[r], f"Krawtchouk reconstruction failed at r={r}"
    assert all(dj >= 0 for dj in d), f"Negative d_j: {min(d)}"
    assert all(Q[r] <= 0 for r in range(k + 1, N + 1)), "Q(r) > 0 for some r > k"

    # Exact lam_req = max_{r=k+1..s} 2^N * C(N-r, s-r) / (-Q[r])
    two_N = Fraction(2 ** N)
    lam_req = max(two_N * math.comb(N - r, s - r) / (-Q[r]) for r in range(k + 1, s + 1))
    A_N = Fraction(math.comb(N, s)) + lam_req * Q[0] / two_N
    B_N = Fraction(2 ** (2 * s - N)) * math.comb(N, s)
    R_exact = B_N / A_N
    R_excl = math.ceil(R_exact) - 1  # largest integer strictly less than R_exact
    assert Fraction(R_excl) < R_exact

    # Build exact rational Farkas multipliers:
    #   wd[j]  = d[j]           (for j where d[j] > 0)
    #   wdc[s] = 1 / (lam_req * R_excl)   ... wait: check scaling!
    # In ShadowLpCore:
    #   farkasCoeffInt = sum wd[j]*(R*K[j][r] - 2^N delta_{jr})
    #                  + wdc[s]*(R*2^N C(N-r, s-r) [r<=s] - sum_{j<=s} C(N-j, s-j) K[j][r])
    #                  + sum wa[r]*2^N
    # Note: to get R * b_j = D_j + a_j, we put wd[j] = d[j] AND add d[j] to wa[j]!
    # Wait: for j <= k, a_j = 0 (for 1<=j<=k) and a_0 = 1, so adding d[j] to wa[j]
    # gives exact R * sum_j d[j] b_j = R * sum_r Q[r] a_r (in 2^N-scaled units)!
    # Then multiply wdc[s] by W_s = R_excl / ... wait:
    # In 2^N-scaled units:
    #   sum_j d[j] * (D_j + a_j) has r-coeff = R_excl * Q[r]
    #   W_s * D_s^c has r-coeff = W_s * (R_excl * 2^N * C(N-r, s-r) [r<=s] - 4^s C(N,s) delta_{r,0})
    #   Wait: we want for all r > k: R_excl * Q[r] + W_s * R_excl * 2^N * C(N-r, s-r) <= 0
    #   i.e., W_s <= -Q[r] / (2^N * C(N-r, s-r)) = 1 / lam_req!
    #   Set W_s = 1 / lam_req!!
    #   Check r = 0:
    #     R_excl * Q[0] + (1/lam_req) * (R_excl * 2^N * C(N, s) - 4^s C(N, s))
    #     = (1/lam_req) * 2^N * [ R_excl * (lam_req * Q[0] / 2^N + C(N, s)) - 2^{2s-N} C(N, s) ]
    #     = (2^N / lam_req) * [ R_excl * A_N - B_N ] < 0 !!
    #   YES!! W_s = 1 / lam_req is SO CLEAN!
    W_s = Fraction(1) / lam_req

    # Compute exact rational wa[r] for r = 0..N:
    # Start with wa[r] = d[r] (to turn D_r into R*b_r = D_r + a_r),
    # then for r > k add surplus = -(R_excl * Q[r] + W_s * R_excl * 2^N * C(N-r, s-r) [r<=s]) / 2^N >= 0!
    wa_frac = [d[r] for r in range(N + 1)]
    for r in range(k + 1, N + 1):
        c_dc = W_s * R_excl * two_N * (math.comb(N - r, s - r) if r <= s else 0)
        surplus = -(R_excl * Q[r] + c_dc) / two_N
        assert surplus >= 0, f"Negative surplus at r={r}: {surplus}"
        wa_frac[r] += surplus

    # Clear all denominators to get exact positive integers!
    all_fracs = [x for x in d if x > 0] + [W_s] + [x for x in wa_frac if x > 0]
    lcm_den = 1
    for f in all_fracs:
        lcm_den = math.lcm(lcm_den, f.denominator)

    wd_int = [(j, int(d[j] * lcm_den)) for j in range(N + 1) if d[j] > 0]
    wdc_int = [(s, int(W_s * lcm_den))]
    wa_int = [(r, int(wa_frac[r] * lcm_den)) for r in range(N + 1) if wa_frac[r] > 0]
    # Reduce by overall gcd!
    g = 0
    for _, v in wd_int + wdc_int + wa_int:
        g = math.gcd(g, v)
    wd_int = [(j, v // g) for j, v in wd_int]
    wdc_int = [(j, v // g) for j, v in wdc_int]
    wa_int = [(j, v // g) for j, v in wa_int]

    # Verify exact integer farkasCoeffInt(N, R_excl, [], wd_int, wdc_int, wa_int, r)
    # matches ShadowLpCore.lean verbatim!
    def coeff_d(j, r):
        return R_excl * K[j][r] - ((2 ** N) if r == j else 0)

    def coeff_dc(t_idx, r):
        part1 = math.comb(N - r, t_idx - r) * R_excl * (2 ** N) if r <= t_idx else 0
        part2 = sum(math.comb(N - j, t_idx - j) * K[j][r] for j in range(t_idx + 1))
        return part1 - part2

    def coeff_a(u, r):
        return (2 ** N) if r == u else 0

    for r in range(k + 1, N + 1):
        val = (sum(w * coeff_d(j, r) for j, w in wd_int)
               + sum(w * coeff_dc(j, r) for j, w in wdc_int)
               + sum(w * coeff_a(j, r) for j, w in wa_int))
        assert val == 0, f"Nonzero coeff at r={r}: {val}"
    val0 = (sum(w * coeff_d(j, 0) for j, w in wd_int)
            + sum(w * coeff_dc(j, 0) for j, w in wdc_int)
            + sum(w * coeff_a(j, 0) for j, w in wa_int))
    assert val0 < 0, f"val0 not negative: {val0}"

    print(f"\n[EXACT MRRW-1 CERT N={N}, t={t}, s={s}, a={a_frac}]")
    print(f"  Exact rational R_lb = {float(R_exact):.6f} => excludes R={R_excl} (proves mu_{N} >= {R_excl + 1})")
    print(f"  Nonzero terms: wd={len(wd_int)}, wdc={len(wdc_int)}, wa={len(wa_int)} (ZERO shadow terms ws=0!)")
    print(f"  Exact integer val0 < 0: {val0} (digits={len(str(-val0))})")
    return {
        "N": N, "k": k, "t": t, "s": s, "a": str(a_frac),
        "R_exact_float": float(R_exact),
        "R_excl": R_excl,
        "wd": wd_int, "wdc": wdc_int, "wa": wa_int,
        "val0": str(val0),
    }


def main():
    alpha_closed, tau0, _ = theoretical_mrrw1_exponent()

    print("\n=== 60-Digit mpmath Convergence to Closed-Form alpha* ===")
    print(f"{'N':>4s} | {'t':>4s} {'s':>4s} | {'log2(R_lb)':>12s} | {'log2(R_lb)/N':>14s} | {'gap to alpha*':>14s}")
    print("-" * 62)
    mp_rows = []
    for N in (25, 33, 65, 101, 161, 241, 401, 601):
        t, s, l2, rate = mp_mrrw1_large_N(N)
        print(f"{N:4d} | {t:4d} {s:4d} | {l2:12.4f} | {rate:14.6f} | {alpha_closed - rate:14.6f}")
        mp_rows.append({"N": N, "t": t, "s": s, "log2_R_lb": l2, "rate": rate})

    c25 = exact_rational_mrrw1_cert(25, 4, 18, Fraction(12867, 1000))
    c33 = exact_rational_mrrw1_cert(33, 5, 22, Fraction(331, 20))

    out = {
        "alpha_closed": alpha_closed,
        "tau0": tau0,
        "mpmath_convergence": mp_rows,
        "certs": {"N25": c25, "N33": c33},
    }
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_farkas/mrrw1_certs.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved mrrw1_certs.json successfully.")


if __name__ == "__main__":
    main()
