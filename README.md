# All-Dimension Degree-One Blaschke Bounds, Resolution of Crouzeix's Hyperbola Problem at alpha = pi/4 and d = 2, and Strict 4x4 Sector Separation Beyond 2pi/13

Author: Lluis Eriksson  
License: MIT

This repository contains the complete manuscript (`paper/main.tex`, `paper/main.pdf`) and four independent verification layers for four theorems and one proposition addressing open questions posed by Michel Crouzeix (SIAM J. Matrix Anal. Appl. 37(1), 2016, arXiv:1601.06159) on $K$-spectral constants for convex sectors $S_\alpha$ and convex hyperbola branches $\Omega_\alpha$:

1. **Theorem 1 (All-Dimension Degree-One Blaschke Bounds on $\Omega_{\pi/4}$ and $S_{\pi/4}$):**
   - For every Hilbert space $\mathcal{H}$, every $A \in \mathcal{B}(\mathcal{H})$ with $W(A) \subset \Omega_{\pi/4} = \{x+iy : x > 0, \, x^2 - y^2 \ge \frac{1}{2}\}$, and every $w \in \mathbb{C}_+$:
     $$\|b_w^{\Omega_{\pi/4}}(A)\| \le \sqrt{1 + \frac{|w+1| - |w-1|}{2}} \le \sqrt{2},$$
     with sharp uniform constant $\sqrt{2}$.
   - On the quarter-plane $S_{\pi/4}$, $\|b_w^{S_{\pi/4}}(A)\| \le \sqrt{1 + \cos(\arg w)} \le \sqrt{2}$ (sharp uniform constant $\sqrt{2}$ attained at $\sqrt{w}\,J_2$ for all $w > 0$), exact parallelogram operator identity, universal quadratic operator positivity $(A^*)^2 A^2 + 3w(A^2 + (A^*)^2) + w^2 I \ge 0$, and an exact Paulsen semidefinite duality characterization of the sufficient completely bounded condition $C_{cb}(S_{\pi/4}, d) \le \sqrt{2}$ (which implies Crouzeix's Open Problem 16, $C(S_{\pi/4}, d) \le \sqrt{2}$).
2. **Theorem 2 (Resolution of Open Problem 13 at $\alpha = \pi/4, d = 2$) & Proposition 1.3 (All-$\alpha$ Axis Cancellation):**
   - $C(\Omega_{\pi/4}, 2) = C_{cb}(\Omega_{\pi/4}, 2) = \sqrt{2} = C(S_{\pi/4}, 2)$, strictly unattained on $\Omega_{\pi/4}$ (contrasting with unique attainment at $J_2$ on $S_{\pi/4}$), plus exact all-$\alpha$ conformal map and axis disk cancellation on $\Omega_\alpha$.
3. **Theorem 3 ($2 \times 2$ Sector Phase Transition at $\alpha = \pi/4$):**
   - Self-contained proof of $\psi_\Omega(A) = \psi_{cb,\Omega}(A) = \max(1, (r + \sqrt{1+r^2})\tanh(\rho_\Omega(z_1, z_2)/2))$ via explicit anti-diagonal similarity $G^{-1} B G$, and the exact second-order curvature sign-flip $c_2^{\mathrm{conj}}(\alpha) = -4 c_2^{\mathrm{real}}(\alpha)$ at $\alpha = \pi/4$.
4. **Theorem 4 (Strict $4 \times 4$ Sector Separation $C(S_\alpha, 4) > C(S_\alpha, 2)$ Beyond $2\pi/13$):**
   - At $\alpha = \pi/6 = 30^\circ$: $C(S_{\pi/6}, 4) > 1529/1000 > 301/200 > C(S_{\pi/6}, 2)$ (exact $\mathbb{Q}(\sqrt{3}, i)$ witness plus Lean 4 kernel certification of the $\mathbb{Z}[\sqrt{3}, i]$ norm inequality vs. 115,405-box FLINT-Arb global bound; also $< 151/100$ in 21,681 boxes).
   - At $\alpha = 2\pi/9 = 40^\circ$: $C(S_{2\pi/9}, 4) > 14525/10000 > 1448/1000 > C(S_{2\pi/9}, 2)$ (IVT + Lagrange-Sylvester FLINT-Arb witness vs. 154,279-box FLINT-Arb global bound).

## Verification Layers

| Layer | Artifact | Command |
| :--- | :--- | :--- |
| 1. Zero-Float Exact & FLINT-Arb | `verify/verify_zero_float.py` | `python verify/verify_zero_float.py` |
| 2. 50-Digit High-Precision Check | `verify/hp_check.py` | `python verify/hp_check.py` |
| 3. Unit & Adversarial Controls | `tests/test_crouzeix_theorems.py` | `pytest -W error -v tests/` |
| 4. Lean 4.36.0 (`Init`-only) | `lean/CrouzeixHyperbola.lean`, `lean/AuditAxioms.lean` | `cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean` |
| 5. Manuscript | `paper/main.tex`, `paper/main.pdf` | `cd paper && pdflatex main.tex` |

## Reproducing All Checks

```bash
pip install python-flint mpmath numpy pytest
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```
