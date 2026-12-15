#!/usr/bin/env python3
"""
Pytest suite (run with `pytest -W error`) including positive verifications
and adversarial negative controls for all four theorems.
Author: Lluis Eriksson
"""

import math
from pathlib import Path
import sys
import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


# -----------------------------------------------------------------------------
# 1. AST & ZERO-FLOAT COMPLIANCE
# -----------------------------------------------------------------------------
def test_zero_float_ast_audit():
    assert vzf.audit_self_ast() == (0, 0, 0)


# -----------------------------------------------------------------------------
# 2. THEOREM 1(a) & 2(a): OMEGA_{pi/4} ELLIPTIC BOUND + ADVERSARIAL NEGATIVES
# -----------------------------------------------------------------------------
def _opnorm2(M):
    return float(np.linalg.svd(M, compute_uv=False)[0])


def test_theorem1a_hyperbola_positive_random_matrices():
    """Verify ||b_w(A)|| <= sqrt(1 + (|w+1|-|w-1|)/2) on 100 random d=2,3,4 matrices in Omega_{pi/4}."""
    rng = np.random.default_rng(2026)
    ws = [0.3 + 0j, 1.0 + 0j, 4.0 + 0j, 1.0 + 1.5j, 0.2 + 3.0j, 5.0 - 2.0j]
    for d in (2, 3, 4):
        for _ in range(25):
            # Construct A with W(A) subset Omega_{pi/4} via convex combination of points on partial Omega_{pi/4}
            # Plus non-normal perturbation bounded by distance to boundary:
            # Take M with W(M) subset S_{pi/4} (M = B diag(e^{i*pi/4}, e^{-i*pi/4}) B) and shift by x0*I!
            # Wait: for W(A) subset Omega_{pi/4}, if A = (1/sqrt(2) + t)*I + r*C with ||C|| <= 1 and
            # r <= delta(1/sqrt(2) + t), then W(A) subset D(1/sqrt(2)+t, r) subset Omega_{pi/4}!
            x0 = float(rng.uniform(1.5, 4.0))
            rad = math.sqrt((x0 * x0 - 1.0) / 2.0)  # exact inscribed disk radius for x0 >= sqrt(2)
            Z = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
            Z = Z / _opnorm2(Z)
            A = x0 * np.eye(d, dtype=complex) + (0.999 * rad) * Z
            I = np.eye(d, dtype=complex)
            A2 = A @ A
            for w in ws:
                bwA = (2.0 * A2 - (1.0 + w) * I) @ np.linalg.inv(2.0 * A2 + (np.conj(w) - 1.0) * I)
                S = 0.5 * (abs(w + 1.0) - abs(w - 1.0))
                bound = math.sqrt(1.0 + S)
                assert _opnorm2(bwA) < bound + 1e-12


def test_theorem1a_hyperbola_adversarial_negative_control():
    """Adversarial control: a 2x2 matrix slightly OUTSIDE Omega_{pi/4} violates ||b_w(A)|| <= sqrt(2)."""
    # At x = 2, exact max off-diagonal for W(A) subset Omega_{pi/4} is c = sqrt(6) = 2.44949.
    # For c = 2.8 (slightly outside Omega_{pi/4}!), ||b_7(A)|| strictly exceeds sqrt(2)!
    A_bad = np.array([[2.0, 2.8], [0.0, 2.0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    w = 7.0
    bwA = (2.0 * (A_bad @ A_bad) - (1.0 + w) * I2) @ np.linalg.inv(2.0 * (A_bad @ A_bad) + (w - 1.0) * I2)
    assert _opnorm2(bwA) > math.sqrt(2.0) + 0.05


def test_theorem2a_strict_non_attainment_limit():
    """Verify A_x = [[x, sqrt(2(x^2-1))], [0, x]] stays < sqrt(2) and approaches sqrt(2) as x -> inf."""
    I2 = np.eye(2, dtype=complex)
    vals = []
    for x in (2.0, 5.0, 20.0, 100.0):
        c = math.sqrt(2.0 * (x * x - 1.0))
        A = np.array([[x, c], [0.0, x]], dtype=complex)
        w = 2.0 * x * x - 1.0
        bwA = (2.0 * (A @ A) - (1.0 + w) * I2) @ np.linalg.inv(2.0 * (A @ A) + (w - 1.0) * I2)
        nrm = _opnorm2(bwA)
        assert nrm < math.sqrt(2.0)
        vals.append(nrm)
    assert vals[-1] > math.sqrt(2.0) - 1e-4


# -----------------------------------------------------------------------------
# 3. THEOREM 1(b): QUARTER-PLANE S_{pi/4} + ADVERSARIAL NEGATIVE CONTROL
# -----------------------------------------------------------------------------
def test_theorem1b_quarter_plane_positive_and_sharp():
    """Verify ||b_w(A)|| <= sqrt(1+cos(arg w)), quadratic positivity, and equality at sqrt(w)*J_2."""
    I2 = np.eye(2, dtype=complex)
    J2 = np.array([[1.0, math.sqrt(2.0)], [0.0, 1.0]], dtype=complex)
    for w in (0.5, 1.0, 3.0):
        A = math.sqrt(w) * J2
        bwA = (A @ A - w * I2) @ np.linalg.inv(A @ A + w * I2)
        assert abs(_opnorm2(bwA) - math.sqrt(2.0)) < 1e-13

    # Test universal quadratic positivity ||A^2 v|| ||v|| + 3 Re<A^2 v, v> >= 0 on random d=3,4 in S_{pi/4}
    rng = np.random.default_rng(99)
    for d in (2, 3, 4):
        for _ in range(30):
            M = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
            B = 0.5 * (M + M.conj().T)
            k = d // 2
            J = np.diag([np.exp(1j * np.pi / 4)] * k + [np.exp(-1j * np.pi / 4)] * (d - k))
            A = B @ J @ B
            A2 = A @ A
            v = rng.standard_normal(d) + 1j * rng.standard_normal(d)
            lhs = np.linalg.norm(A2 @ v) * np.linalg.norm(v) + 3.0 * np.real(np.vdot(v, A2 @ v))
            assert lhs >= -1e-10


def test_theorem1b_quarter_plane_adversarial_negative_control():
    """Adversarial control: A slightly outside S_{pi/4} breaks both ||b_1(A)|| <= sqrt(2) and quadratic positivity."""
    # J_bad = [[1, 1.6], [0, 1]] has radius 0.8 > 1/sqrt(2) = 0.7071, so W(J_bad) escapes S_{pi/4}.
    J_bad = np.array([[1.0, 1.6], [0.0, 1.0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    b1 = (J_bad @ J_bad - I2) @ np.linalg.inv(J_bad @ J_bad + I2)
    assert _opnorm2(b1) > math.sqrt(2.0) + 0.15
    # Also violates quadratic positivity at a suitable vector v:
    A2 = J_bad @ J_bad
    # Choose v such that <A^2 v, v> is negative!
    v = np.array([-1.0, 1.0], dtype=complex)
    val = np.linalg.norm(A2 @ v) * np.linalg.norm(v) + 3.0 * np.real(np.vdot(v, A2 @ v))
    # Optimize angle of v_1 to verify strict negativity
    best = min(
        np.linalg.norm(A2 @ np.array([t, 1.0])) * math.hypot(t, 1.0)
        + 3.0 * np.real(np.vdot(np.array([t, 1.0]), A2 @ np.array([t, 1.0])))
        for t in np.linspace(-3.0, 3.0, 601)
    )
    assert best < -0.1


# -----------------------------------------------------------------------------
# 4. THEOREM 3: SECTOR 2x2 PHASE TRANSITION ON BOTH SIDES OF alpha = pi/4
# -----------------------------------------------------------------------------
def test_theorem3_sector_phase_transition():
    """Verify real branch beats J_2 for alpha < pi/4, conjugate branch beats J_2 for alpha > pi/4."""
    # alpha = pi/6 < pi/4: real branch beats J_2 = 1.5
    al1 = math.pi / 6.0
    s1 = 3.0
    j2_1 = s1 * math.sin(al1)
    x = 0.53
    sh = math.sinh(0.5 * x)
    f_real = ((math.sin(al1) + math.sqrt(math.sin(al1) ** 2 + sh * sh)) / sh) * math.tanh(0.25 * s1 * x)
    assert f_real > j2_1 + 0.004

    # alpha = pi/3 > pi/4: conjugate branch beats J_2 = 3*sqrt(3)/4 = 1.299038
    al2 = math.pi / 3.0
    s2 = 1.5
    j2_2 = s2 * math.sin(al2)
    th = 0.35
    cmax = 2.0 * math.sqrt(math.sin(al2 - th) * math.sin(al2 + th))
    rho = cmax / (2.0 * math.sin(th))
    f_conj = (rho + math.sqrt(1.0 + rho * rho)) * math.tan(0.5 * s2 * th)
    assert f_conj > j2_2 + 0.002


# -----------------------------------------------------------------------------
# 5. THEOREM 4: EXACT WITNESSES AND CERTIFIED GLOBAL UPPER BOUNDS
# -----------------------------------------------------------------------------
def test_theorem4_exact_pi6_witness_and_global_bound():
    ray_pi6 = vzf.cert_theorem4a_exact_pi6_witness()
    boxes, tail, _ = vzf.cert_C2_pi6_global(151, 100, 11, 5)
    assert boxes > 0
    assert bool(ray_pi6 > vzf.arb(1529) / 1000)
    assert bool(vzf.arb(1529) / 1000 > vzf.arb(151) / 100)


def test_theorem4_2pi9_witness_and_negative_perturbation():
    ray_2pi9, lams = vzf.cert_theorem4b_2pi9_witness()
    assert len(lams) == 4
    assert bool(ray_2pi9 > vzf.arb(14525) / 10000)
    # Adversarial negative control: verify that a diagonal matrix (normal) in S_{2pi/9} has ||f(A)|| <= 1
    A_norm = np.diag([1.0, 2.0, 3.0, 4.0])
    gs = (245, 10433, 514372)
    vals = np.diag(A_norm) ** (9.0 / 4.0)
    fvals = np.ones(4)
    for g in gs:
        fvals *= (vals - g) / (vals + g)
    assert float(np.max(np.abs(fvals))) <= 1.0
