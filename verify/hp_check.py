#!/usr/bin/env python3
"""
50-digit arbitrary-precision mpmath verification suite for:
  "All-Dimension Degree-One Blaschke Bounds, Resolution of Crouzeix's Hyperbola
   Problem at alpha = pi/4 and d = 2, and Strict 4x4 Sector Separation Beyond 2*pi/13"
  Author: Lluis Eriksson
"""

import mpmath as mp

mp.mp.dps = 55


def verify_theorem1a_elliptic():
    """Verify Theorem 1(a) elliptic factorization and norm bound to 50 digits."""
    # Test 15 diverse complex w in C_+ (including t < 1, t = 1, t > 1, large Im)
    ws = [
        mp.mpc("0.5", "0"),
        mp.mpc("1", "0"),
        mp.mpc("3", "0"),
        mp.mpc("0.5", "0.5"),
        mp.mpc("1", "1"),
        mp.mpc("1", "2"),
        mp.mpc("2", "1"),
        mp.mpc("2", "3"),
        mp.mpc("4", "3"),
        mp.mpc("0.01", "10"),
        mp.mpc("10", "1"),
        mp.mpc("10", "100"),
        mp.mpc("0.1", "0.2"),
        mp.mpc("7.5", "-2.5"),
        mp.mpc("1.2", "-4.8"),
    ]
    for w in ws:
        Rp = abs(w + 1)
        Rm = abs(w - 1)
        S = (Rp - Rm) / 2
        T = (Rp + Rm) / 2
        target = mp.sqrt(1 + S)
        assert target <= mp.sqrt(2) + mp.mpf("1e-50")
        if abs(mp.im(w)) > 0 or mp.re(w) < 1:
            assert target < mp.sqrt(2) - mp.mpf("1e-30")

        # Verify algebraic factorization for w != 1 with Im(w) >= 0 (use conj if Im < 0)
        ww = mp.conj(w) if mp.im(w) < 0 else w
        if abs(ww - 1) > mp.mpf("1e-20"):
            u = mp.sqrt(T + 1)
            v = mp.sqrt(T - 1)
            p = mp.sqrt(1 + S)
            q = mp.sqrt(1 - S)
            E = mp.sqrt(T + S)
            F = mp.sqrt(T + 2 * S + 1)
            a = u * q / 2
            b = v * p / 2
            p1 = mp.mpc(a, b)
            p2 = -p1
            s_th = p / (mp.sqrt(2) * E)
            cos_th = F / (mp.sqrt(2) * E)
            sin_th = v / (mp.sqrt(2) * E)
            em = mp.mpc(cos_th, -sin_th)
            ep = mp.mpc(cos_th, sin_th)
            d1 = s_th - a * cos_th + b * sin_th
            d2 = s_th + a * cos_th + b * sin_th
            assert d1 > 0 and d2 > 0
            assert abs(d1 * d2 - S * (T + 1) / 4) < mp.mpf("1e-48")
            r1 = -2 * d1 * em
            r2 = -2 * d2 * ep
            Rew = T * S
            c1 = (-Rew / (p1 - p2)) / r1
            c2 = (Rew / (p1 - p2)) / r2
            c0 = 1 - c1 - c2
            a_u = r2 / (p1 - p2)
            a_v = r1 / (p1 - p2)
            tau = -S / (T + 1)
            g0 = c0 + tau * (1 + a_u - a_v)
            g1 = c1 + tau * (-1 - a_u)
            g2 = c2 + tau * (-1 + a_v)
            g3 = tau
            lam_c = -(g2 * mp.conj(g3)) / (g0 * mp.conj(g1))
            assert abs(mp.im(lam_c)) < mp.mpf("1e-48") and mp.re(lam_c) > 0
            lam = mp.re(lam_c)
            bsq = (1 + lam) * (abs(g0) ** 2 + abs(g1) ** 2 + (abs(g2) ** 2 + abs(g3) ** 2) / lam)
            assert abs(bsq - (1 + S)) < mp.mpf("1e-48")
            # Pointwise check at z = 2.3 + 0.7i in Omega_{pi/4}
            z = mp.mpc("2.3", "0.7")
            bw = (2 * z * z - 1 - ww) / (2 * z * z - 1 + mp.conj(ww))
            Up = 1 + r1 / (z - p1)
            Um = 1 + r2 / (z - p2)
            assert abs(Up) < 1 and abs(Um) < 1
            assert abs(bw - (g0 + g1 * Up + g2 * Um + g3 * Up * Um)) < mp.mpf("1e-48")

    # Test 50-digit operator norm on an explicit 2x2 matrix inside Omega_{pi/4}
    # A = [[2, sqrt(6)], [0, 2]]: W(A) is disk centered at 2, radius sqrt(6)/2 = sqrt(3/2) = delta(2)!
    # Check delta(2) = sqrt((4 - 1)/2) = sqrt(3/2), so c = 2*delta(2) = sqrt(6)!
    A = mp.matrix([[mp.mpf(2), mp.sqrt(6)], [mp.mpf(0), mp.mpf(2)]])
    I2 = mp.eye(2)
    for w in [mp.mpc("1", "0"), mp.mpc("7", "0"), mp.mpc("2", "3")]:
        num = 2 * (A * A) - (1 + w) * I2
        den = 2 * (A * A) + (mp.conj(w) - 1) * I2
        M = num * (den ** -1)
        # Operator norm of 2x2 matrix M: sqrt(lambda_max(M^* M))
        G = M.transpose_conj() * M
        tr = mp.re(G[0, 0] + G[1, 1])
        dt = mp.re(G[0, 0] * G[1, 1] - G[0, 1] * G[1, 0])
        opnorm = mp.sqrt((tr + mp.sqrt(tr * tr - 4 * dt)) / 2)
        S = (abs(w + 1) - abs(w - 1)) / 2
        assert opnorm < mp.sqrt(1 + S)


def verify_theorem1b_quarter_plane():
    """Verify Theorem 1(b) parallelogram identity & sharp equality at J_2 to 50 digits."""
    J2 = mp.matrix([[mp.mpf(1), mp.sqrt(2)], [mp.mpf(0), mp.mpf(1)]])
    I2 = mp.eye(2)
    for w in [mp.mpf("0.25"), mp.mpf("1"), mp.mpf("4")]:
        sw = mp.sqrt(w)
        Up = (J2 - sw * I2) * ((J2 + mp.j * sw * I2) ** -1)
        Um = (J2 - sw * I2) * ((J2 - mp.j * sw * I2) ** -1)
        bw = (J2 * J2 - w * I2) * ((J2 * J2 + w * I2) ** -1)
        # Parallelogram identity: bw^* bw + (Up Um)^* (Up Um) == Up^* Up + Um^* Um
        lhs = bw.transpose_conj() * bw + (Up * Um).transpose_conj() * (Up * Um)
        rhs = Up.transpose_conj() * Up + Um.transpose_conj() * Um
        for i in range(2):
            for j in range(2):
                assert abs(lhs[i, j] - rhs[i, j]) < mp.mpf("1e-48")
        # Sharp norm == sqrt(2) at w = 1 (and all w > 0? Wait: check!)
        G = bw.transpose_conj() * bw
        tr = mp.re(G[0, 0] + G[1, 1])
        dt = mp.re(G[0, 0] * G[1, 1] - G[0, 1] * G[1, 0])
        opnorm = mp.sqrt((tr + mp.sqrt(max(mp.mpf(0), tr * tr - 4 * dt))) / 2)
        if w == 1:
            assert abs(opnorm - mp.sqrt(2)) < mp.mpf("1e-48")
        else:
            assert opnorm <= mp.sqrt(2) + mp.mpf("1e-48")


def verify_theorem2b_and_3():
    """Verify all-alpha hyperbola axis disk cancellation & sector curvature sign-flip."""
    for deg in [15, 30, 45, 60, 75]:
        al = mp.pi * deg / 180
        nu = mp.pi / (2 * al)
        x = 2 / mp.cos(al)  # strictly > sec(alpha)
        u = mp.acosh(x)
        delta = mp.sin(al) * mp.sqrt(x * x - 1)
        # Derivative of Phi(x) = cosh(nu * acosh(x))
        rho = (nu * mp.tanh(nu * u)) / (2 * mp.sinh(u))
        lhs = 2 * delta * rho
        rhs = (mp.pi * mp.sin(al) / (2 * al)) * mp.tanh(nu * u)
        assert abs(lhs - rhs) < mp.mpf("1e-48")
        assert lhs < mp.pi * mp.sin(al) / (2 * al)

    # Curvature function psi(alpha) = 12*alpha^2/sin^2(alpha) - (8*alpha^2 + pi^2)
    def psi(al):
        return 12 * al * al / (mp.sin(al) ** 2) - (8 * al * al + mp.pi ** 2)

    assert psi(mp.pi / 6) > 0
    assert abs(psi(mp.pi / 4)) < mp.mpf("1e-50")
    assert psi(mp.pi / 3) < 0
    assert abs(psi(mp.pi / 2)) < mp.mpf("1e-50")


def verify_theorem4_witnesses_50dps():
    """Independent 50-digit mpmath check of both 4x4 witnesses."""
    # (a) alpha = pi/6
    B1 = mp.matrix([
        [3, 0, -7, -2],
        [0, 0, -2, -4],
        [-7, -2, 3, 0],
        [-2, -4, 0, 0],
    ])
    al1 = mp.pi / 6
    J1 = mp.diag([mp.exp(mp.j * al1), mp.exp(mp.j * al1), mp.exp(-mp.j * al1), mp.exp(-mp.j * al1)])
    A1 = B1 * J1 * B1
    A1_3 = A1 * A1 * A1
    I4 = mp.eye(4)
    fA1 = I4
    for g in (360, 8000, 225000):
        fA1 = fA1 * (A1_3 - g * I4) * ((A1_3 + g * I4) ** -1)
    v1 = mp.matrix([[20], [-4 + 5 * mp.j], [2 + 20 * mp.j], [5 - 5 * mp.j]])
    w1 = fA1 * v1
    ray1 = mp.sqrt(sum(abs(w1[i]) ** 2 for i in range(4)) / sum(abs(v1[i]) ** 2 for i in range(4)))
    assert abs(ray1 - mp.mpf("1.529074364162024818906148545564334972109")) < mp.mpf("1e-35")

    # (b) alpha = 2*pi/9
    B2 = mp.matrix([
        [9, 0, -18, 5],
        [0, 0, 5, -6],
        [-18, 5, 9, 0],
        [5, -6, 0, 0],
    ])
    al2 = 2 * mp.pi / 9
    J2m = mp.diag([mp.exp(mp.j * al2), mp.exp(mp.j * al2), mp.exp(-mp.j * al2), mp.exp(-mp.j * al2)])
    A2 = B2 * J2m * B2
    evals, V = mp.eig(A2)
    fvals = []
    for ev in evals:
        assert abs(mp.im(ev)) < mp.mpf("1e-45") and mp.re(ev) > 0
        evs = mp.re(ev) ** (mp.mpf(9) / 4)
        fv = mp.mpf(1)
        for g in (245, 10433, 514372):
            fv *= (evs - g) / (evs + g)
        fvals.append(fv)
    fA2 = V * mp.diag(fvals) * (V ** -1)
    v2 = mp.matrix([[3 - 20 * mp.j], [-4 - 8 * mp.j], [20], [7 + 5 * mp.j]])
    w2 = fA2 * v2
    ray2 = mp.sqrt(sum(abs(w2[i]) ** 2 for i in range(4)) / sum(abs(v2[i]) ** 2 for i in range(4)))
    assert abs(ray2 - mp.mpf("1.4525799150911844090928607292305")) < mp.mpf("1e-28")


def main():
    verify_theorem1a_elliptic()
    verify_theorem1b_quarter_plane()
    verify_theorem2b_and_3()
    verify_theorem4_witnesses_50dps()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
