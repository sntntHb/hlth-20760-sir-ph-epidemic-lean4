#!/usr/bin/env python3
"""
Independent Pure-Python Verification Suite for HLTH-20760
(Avram, Adenane, Halanay 2022, Symmetry 14(5):995 / arXiv:2205.03700)

Uses only Python standard library (fractions, math, cmath, random).
Verifies:
  1. Open Problem 1 (Proposition 2 positivity + endemic equilibrium in simplex)
     across 200 randomized multi-stage (n = 1..6) SIR-PH-FA systems in exact Fraction.
  2. SAIRS-FA Local Stability Conjecture (n = 2, 4D, all 9 parameters)
     across 1,000 randomized systems in exact Fraction (characteristic polynomial,
     Lemma l:id determinant identity, H3 > 0, and numerical eigenvalues Re(z) < 0).
  3. Open Problem 2 Disproof at Sharp n = 3 (5D) exact witness:
     - exact equilibrium, strict positivity, simplex conservation,
     - exact 5x5 characteristic polynomial and H4 < 0,
     - Durand-Kerner computation of all 5 eigenvalues confirming Re(lambda) > 0,
     - RK4 ODE integration demonstrating growing sustained epidemic oscillations.
"""

from fractions import Fraction
import cmath
import math
import random


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(n)]


def poly_sub(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0)) for i in range(n)]


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def det_poly(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    res = [Fraction(0)]
    for col in range(n):
        if M[0][col] == [Fraction(0)]:
            continue
        sub = [[M[r][c] for c in range(n) if c != col] for r in range(1, n)]
        term = poly_mul(M[0][col], det_poly(sub))
        res = poly_add(res, term) if col % 2 == 0 else poly_sub(res, term)
    return res


def poly_eval_complex(coeffs_desc, z):
    """Evaluate monic/general polynomial given in descending powers [c0, c1, ..., cn]."""
    val = 0j
    for c in coeffs_desc:
        val = val * z + c
    return val


def durand_kerner(coeffs_desc, max_iter=2000, tol=1e-14):
    """Pure-Python Durand-Kerner root finder for monic polynomials."""
    deg = len(coeffs_desc) - 1
    lead = coeffs_desc[0]
    c = [x / lead for x in coeffs_desc]
    radius = 1.0 + max(abs(x) for x in c[1:])
    roots = [radius * cmath.exp(2j * math.pi * (k + 0.137) / deg) for k in range(deg)]
    for _ in range(max_iter):
        max_step = 0.0
        new_roots = list(roots)
        for i in range(deg):
            denom = 1.0 + 0j
            for j in range(deg):
                if i != j:
                    denom *= (roots[i] - roots[j])
            step = poly_eval_complex(c, roots[i]) / denom
            new_roots[i] = roots[i] - step
            max_step = max(max_step, abs(step))
        roots = new_roots
        if max_step < tol:
            break
    # Polish with Newton steps
    dcoeffs = [c[k] * (deg - k) for k in range(deg)]
    for i in range(deg):
        z = roots[i]
        for _ in range(20):
            fz = poly_eval_complex(c, z)
            dfz = poly_eval_complex(dcoeffs, z)
            if abs(dfz) == 0:
                break
            z -= fz / dfz
        roots[i] = z
    return roots


def verify_open_problem_1(num_trials=200, seed=20760):
    rng = random.Random(seed)
    for trial in range(num_trials):
        n = rng.randint(1, 6)
        L = Fraction(rng.randint(1, 20), rng.randint(1, 10))
        gs = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        gr = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        delta = [Fraction(rng.randint(0, 10), rng.randint(1, 10)) for _ in range(n)]
        # Construct random Markovian sub-generator A (off-diag >= 0, col sums <= 0)
        A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        a_vec = [Fraction(rng.randint(0, 10), rng.randint(1, 10)) for _ in range(n)]
        for k in range(n):
            off_sum = Fraction(0)
            for j in range(n):
                if j != k:
                    val = Fraction(rng.randint(0, 8), rng.randint(1, 5))
                    A[j][k] = val
                    off_sum += val
            A[k][k] = -(off_sum + a_vec[k])
        V = [[(delta[j] + L if j == k else Fraction(0)) - A[j][k] for k in range(n)] for j in range(n)]
        # Choose positive eigenvector i0 > 0 and construct rank-1 B = (V i0) u^T / (u . i0) * R
        i0 = [Fraction(rng.randint(1, 15)) for _ in range(n)]
        Vi0 = [sum(V[j][k] * i0[k] for k in range(n)) for j in range(n)]
        # Ensure Vi0 >= 0 (guaranteed if we pick A small enough or directly check; here construct strictly positive Vi0)
        if any(x < 0 for x in Vi0) or sum(Vi0) <= 0:
            # Make A diagonal-dominant enough via scaling i0 = V^{-1} e_0? Instead scale L up so Vi0 > 0
            shift = max(-min(Vi0), Fraction(0)) + Fraction(1)
            for j in range(n):
                V[j][j] += shift
                delta[j] += shift
            Vi0 = [sum(V[j][k] * i0[k] for k in range(n)) for j in range(n)]
        s_dfe = (L + gr) / (L + gs + gr)
        R0 = Fraction(rng.randint(11, 50), 10)
        R = R0 / s_dfe
        # Rank-1 nonnegative B with (1/R) B i0 = V i0
        sum_i0 = sum(i0)
        B = [[R * Vi0[j] / sum_i0 for _ in range(n)] for j in range(n)]
        b_vec = [sum(B[j][k] for j in range(n)) for k in range(n)]
        # Verify Theorem 1 identity and positivity
        b_i0 = sum(b_vec[k] * i0[k] for k in range(n))
        a_i0 = sum(a_vec[k] * i0[k] for k in range(n))
        d_i0 = sum(delta[k] * i0[k] for k in range(n))
        denom = b_i0 - R * (gr / (gr + L)) * a_i0
        denom_rhs = R * ((L / (gr + L)) * a_i0 + d_i0 + L * sum_i0)
        assert denom == denom_rhs and denom > 0
        s_ee = Fraction(1) / R
        c = L * (R0 - 1) * (L + gs + gr) / ((L + gr) * denom)
        i_ee = [c * x for x in i0]
        r_ee = (gs * s_ee + sum(a_vec[k] * i_ee[k] for k in range(n))) / (L + gr)
        # Equilibrium equations
        assert L - sum(b_vec[k] * i_ee[k] for k in range(n)) * s_ee - (L + gs) * s_ee + gr * r_ee == 0
        for j in range(n):
            assert s_ee * sum(B[j][k] * i_ee[k] for k in range(n)) - sum(V[j][k] * i_ee[k] for k in range(n)) == 0
        assert gs * s_ee + sum(a_vec[k] * i_ee[k] for k in range(n)) - (L + gr) * r_ee == 0
        tot = s_ee + sum(i_ee) + r_ee
        assert tot == Fraction(1) - sum(delta[k] * i_ee[k] for k in range(n)) / L
        assert 0 < tot <= 1
    print(f"[PASS] Open Problem 1: {num_trials}/{num_trials} randomized n-stage (n=1..6) SIR-PH-FA systems exact-verified.")


def verify_sairs_fa_stability(num_trials=1000, seed=20761):
    rng = random.Random(seed)
    for trial in range(num_trials):
        L = Fraction(rng.randint(1, 20), rng.randint(1, 10))
        ei = Fraction(rng.randint(1, 20), rng.randint(1, 10))
        er = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        g = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        d = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        gs = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        gr = Fraction(rng.randint(0, 20), rng.randint(1, 10))
        be = Fraction(rng.randint(0, 30), rng.randint(1, 5))
        bi = Fraction(rng.randint(0, 30), rng.randint(1, 5))
        v0 = L + gr + gs
        v1 = L + ei + er
        v2 = L + g + d
        if bi * ei + be * v2 == 0:
            bi = Fraction(1)
        R = (bi * ei + be * v2) / (v1 * v2)
        s_dfe = (L + gr) / v0
        R0 = R * s_dfe
        if R0 <= 1:
            scale = (Fraction(1) / R0) * Fraction(rng.randint(11, 50), 10)
            be *= scale
            bi *= scale
            R = (bi * ei + be * v2) / (v1 * v2)
            R0 = R * s_dfe
        assert R0 > 1
        v3 = (v1 + gr) * v2 + gr * ei
        s_ee = Fraction(1) / R
        f = L * (R0 - 1) * v0 * v1 * v2 / (L * v3 + gr * d * ei)
        u = be * s_ee
        q = v1 - u
        assert q * v2 == bi * s_ee * ei
        c1 = (q + v2) + (L + v0 + f)
        c2 = (q + v2) * (L + v0 + f) + L * v0 + (L + gr + u) * f
        c3 = (q + v2) * L * v0 + ((u + q + v2) * L + (v2 + L + ei) * gr + (u + q) * v2) * f
        c4 = (L * (u + q) * v2 + gr * (L * v2 + ei * (L + d))) * f
        assert c4 == L * v0 * v1 * v2 * (R0 - 1)
        H3 = c1 * c2 * c3 - c1 * c1 * c4 - c3 * c3
        assert c1 > 0 and c2 > 0 and c3 > 0 and c4 > 0 and H3 > 0
        # Check exact 4x4 Jacobian determinant on first 50 trials
        if trial < 50:
            J = [
                [-(L + gs + f), -u, -bi * s_ee, gr],
                [f, -q, bi * s_ee, Fraction(0)],
                [Fraction(0), ei, -v2, Fraction(0)],
                [gs, er, g, -(L + gr)],
            ]
            Mz = [[([-J[r][c], Fraction(1)] if r == c else [-J[r][c]]) for c in range(4)] for r in range(4)]
            cp = det_poly(Mz)
            assert cp == [c4, c3, c2, c1, Fraction(1)]
            roots = durand_kerner([1.0, float(c1), float(c2), float(c3), float(c4)])
            assert all(z.real < 0 for z in roots)
    print(f"[PASS] SAIRS-FA Conjecture (n=2, 4D): {num_trials}/{num_trials} randomized 9-parameter systems verified (H3 > 0, Re(z) < 0).")


def verify_n3_counterexample():
    L = Fraction(1)
    gs = Fraction(1)
    gr = Fraction(20000)
    r0 = Fraction(4000000)
    r1 = Fraction(20000)
    r2 = Fraction(20000)
    eps_back = Fraction(1)
    delta = [Fraction(1), Fraction(0), Fraction(0)]
    b = [Fraction(4400000), Fraction(0), Fraction(0)]
    A = [
        [-r0, Fraction(0), eps_back],
        [r0, -r1, Fraction(0)],
        [Fraction(0), r1, -(r2 + eps_back)],
    ]
    a = [-sum(A[j][k] for j in range(3)) for k in range(3)]
    V = [[(delta[j] + L if j == k else Fraction(0)) - A[j][k] for k in range(3)] for j in range(3)]
    i0 = [Fraction(400060002), Fraction(80008000000), Fraction(80000000000)]
    Vi0 = [sum(V[j][k] * i0[k] for k in range(3)) for j in range(3)]
    assert Vi0[1] == 0 and Vi0[2] == 0
    R = (b[0] * i0[0]) / Vi0[0]
    s_dfe = (L + gr) / (L + gs + gr)
    R0 = R * s_dfe
    assert R0 == Fraction(440044001100000, 400040202030001) and R0 > 1
    s_ee = Fraction(1) / R
    denom = sum(b[k] * i0[k] for k in range(3)) - R * (gr / (gr + L)) * sum(a[k] * i0[k] for k in range(3))
    c_scale = L * (R0 - 1) * (L + gs + gr) / ((L + gr) * denom)
    i_ee = [c_scale * x for x in i0]
    r_ee = (gs * s_ee + sum(a[k] * i_ee[k] for k in range(3))) / (L + gr)
    assert s_ee > 0 and r_ee > 0 and all(x > 0 for x in i_ee)
    tot = s_ee + sum(i_ee) + r_ee
    assert tot == Fraction(2648577686515503140001, 2648977764510002200000) < 1

    bi = b[0] * i_ee[0]
    sb = s_ee * b[0]
    J = [
        [-(L + gs + bi), -sb, Fraction(0), Fraction(0), gr],
        [bi, sb - V[0][0], -V[0][1], -V[0][2], Fraction(0)],
        [Fraction(0), -V[1][0], -V[1][1], -V[1][2], Fraction(0)],
        [Fraction(0), -V[2][0], -V[2][1], -V[2][2], Fraction(0)],
        [gs, a[0], a[1], a[2], -(L + gr)],
    ]
    Mz = [[([-J[r][c], Fraction(1)] if r == c else [-J[r][c]]) for c in range(5)] for r in range(5)]
    cp = det_poly(Mz)
    c5, c4, c3, c2, c1, c0 = cp
    assert c0 == 1
    assert c1 == Fraction(14660800591354228952010600004, 240852284038142502080001)
    assert c2 == Fraction(31390212116148368758669176667, 8027606707267356667)
    assert c3 == Fraction(13524683345653005757465842651655846662, 80284094679380834026667)
    assert c4 == Fraction(76956070153776449656524400142744559980, 24082820121802070001)
    assert c5 == Fraction(3200623955992479992, 1)

    H4 = (c1 * c2 - c3) * (c3 * c4 - c2 * c5) - (c1 * c4 - c5) ** 2
    assert H4 < 0
    print(f"[PASS] Open Problem 2 (n=3, 5D Counterexample): exact equilibrium & charpoly verified; H4 = {float(H4):.6e} < 0.")

    # Compute all 5 eigenvalues via Durand-Kerner
    roots = durand_kerner([1.0, float(c1), float(c2), float(c3), float(c4), float(c5)])
    roots.sort(key=lambda z: -z.real)
    print("  Eigenvalues of witJ (sorted by Re(lambda)):")
    for idx, z in enumerate(roots):
        res = abs(poly_eval_complex([1.0, float(c1), float(c2), float(c3), float(c4), float(c5)], z))
        print(f"    lambda_{idx+1} = {z.real:+.10f} {z.imag:+.10f}i   (|P(z)| = {res:.3e})")
    assert roots[0].real > 0 and roots[1].real > 0
    print(f"  Unstable Hopf pair confirmed: Re(lambda_1,2) = {roots[0].real:+.6f} > 0, omega = {abs(roots[0].imag):.6f}")

    # Pure-Python RK4 ODE simulation near endemic equilibrium
    Lf, gsf, grf = float(L), float(gs), float(gr)
    r0f, r1f, r2f, epsf = float(r0), float(r1), float(r2), float(eps_back)
    b0f = float(b[0])

    def rhs(state):
        s, i0_, i1_, i2_, r_ = state
        ds = Lf - b0f * i0_ * s - (Lf + gsf) * s + grf * r_
        di0 = (s * b0f - (Lf + 1.0 + r0f)) * i0_ + epsf * i2_
        di1 = r0f * i0_ - (Lf + r1f) * i1_
        di2 = r1f * i1_ - (Lf + r2f + epsf) * i2_
        dr = gsf * s + r2f * i2_ - (Lf + grf) * r_
        return (ds, di0, di1, di2, dr)

    eq = (float(s_ee), float(i_ee[0]), float(i_ee[1]), float(i_ee[2]), float(r_ee))
    # Perturb s slightly by +1e-5
    y = (eq[0] + 1e-5, eq[1], eq[2], eq[3], eq[4] - 1e-5)
    dt = 2.0e-7  # stiff timescale r0 = 4e6 => dt * r0 = 0.8 (well inside RK4 stability region)
    steps = 125000  # T = 0.025 (~200 oscillation cycles; exp(77.63 * 0.0125) ~= 2.64)
    init_dev = abs(y[0] - eq[0])
    max_dev_first_half = 0.0
    max_dev_second_half = 0.0
    for step in range(steps):
        k1 = rhs(y)
        y2 = tuple(y[m] + 0.5 * dt * k1[m] for m in range(5))
        k2 = rhs(y2)
        y3 = tuple(y[m] + 0.5 * dt * k2[m] for m in range(5))
        k3 = rhs(y3)
        y4 = tuple(y[m] + dt * k3[m] for m in range(5))
        k4 = rhs(y4)
        y = tuple(y[m] + (dt / 6.0) * (k1[m] + 2.0 * k2[m] + 2.0 * k3[m] + k4[m]) for m in range(5))
        dev = abs(y[0] - eq[0])
        if step < steps // 2:
            if dev > max_dev_first_half:
                max_dev_first_half = dev
        else:
            if dev > max_dev_second_half:
                max_dev_second_half = dev
    assert max_dev_second_half > 2.0 * max_dev_first_half > init_dev
    print(f"[PASS] RK4 ODE simulation (T={steps*dt:.4f}): |s(t) - s_ee| grew from {init_dev:.2e} -> {max_dev_first_half:.2e} (1st half) -> {max_dev_second_half:.2e} (2nd half), confirming growing oscillations.")


if __name__ == "__main__":
    verify_open_problem_1()
    verify_sairs_fa_stability()
    verify_n3_counterexample()
    print("\nALL INDEPENDENT VERIFICATIONS PASSED.")
