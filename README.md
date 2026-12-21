# Spectral Resolution and a Variational Principle for Synthetic Arithmetic Intersection Energy

[![Paper PDF](https://img.shields.io/badge/paper-PDF%20v2.0.0-blue)](paper/paper.pdf)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1%20(56%20theorems)-blueviolet)](lean/)

This repository contains the **v2.0.0** mathematical preprint and a self-contained Lean 4 formalization extending the **synthetic intersection theory (SIT)** framework introduced in the December 19, 2026 OpenAI preprint *The Riemann hypothesis for elliptic curves over $\mathbb{Q}$ and their symmetric powers*.

> **Conditionality Notice.** All arithmetic consequences in the paper are proved **conditionally** on the explicitly catalogued black-box inputs from the December 19, 2026 RH manuscript (`openai/math`, Family 386) and standard automorphic/analytic inputs (Newton–Thorne, Carneiro–Chandee–Milinovich, Beurling). The Lean 4 package formally verifies the abstract algebraic, orthogonal-invariance, Gram-perturbation/surjectivity, variational-squeezing, non-attainment, dual-phase cancellation, and integer-multiplicity-recovery architecture with **zero `sorry`**, **zero `admit`**, and **zero custom `axiom`** (all upstream analytic inputs are passed as explicit structure hypotheses).

---

## Main Results (`paper/paper.pdf` — v2.0.0)

Let $E/\mathbb{Q}$ be a non-CM elliptic curve, and fix the full restriction system and cofinite good prime set from the RH manuscript. For any regular profile $P$, write $f_P(t,\gamma) = e^{t/2} P(t,\gamma)$, let $Z_m \subset \mathbb{R}$ be the set of critical-line zero ordinates of $\Lambda(\operatorname{Sym}^m E, s)$ with multiplicities $r_m(u)$, and let $z^P_{mk,u}$ be the Fourier coefficients of the Peter–Weyl matrix projections of $f_P$ in a fixed orthonormal basis adapted to $\operatorname{Sym}^m$ ($d_m = m+1$).

1. **Theorem 1.1 (Infinite-Series Peter–Weyl Spectral Lower Bound).** For every regular profile $P$ and every $t_0 > 0$,
   $$E(P, t_0) \;\ge\; \sum_{m \ge 1} \sum_{u \in Z_m} \frac{r_m(u)}{2(m+1)} \sum_{k=1}^{(m+1)^2} |z^P_{mk,u}|^2 \;\ge\; \sum_{m \ge 1} \sum_{u \in Z_m} \frac{r_m(u)}{2(m+1)} |\widehat{a}_m(u)|^2.$$
2. **Theorem 1.2 (Exact Spectral Variational Principle).** For any finite symmetric frequency set $F$ and conjugate-symmetric complex constraints $c_{mk,-u} = \overline{c_{mk,u}}$, there exist nonnegative regular profiles achieving the constraints **exactly**, and uniformly in $t_0 > 0$:
   $$\inf_{P \in \mathscr{C}(c)} E(P, t_0) \;=\; \inf_{P \in \mathscr{C}(c)} \sup_{s > 0} E(P, s) \;=\; \sum_{(m,u)\in F} \frac{r_m(u)}{2(m+1)} \sum_{k \in J_m} |c_{mk,u}|^2.$$
3. **Theorem 1.3 (Strict Energy Gap on Bounded Support & Non-Attainment of the Infimum).** Whenever $c \neq 0$ and the time-support diameter of $P \in \mathscr{C}(c)$ is at most $A > 0$, there exists $\kappa_{E,A,F} > 0$ such that $E(P, t_0) \ge D(c) + \kappa_{E,A,F}\|c\|^2$ for all $t_0 > 0$ (proved via both Beurling sampling and an independent self-contained sampling proof). Consequently, no compactly supported minimizer exists, every minimizing sequence has support diameter $\to \infty$, and even outside $Z_m$ (where $D(c) = 0$) every feasible profile has strictly positive energy.
4. **Theorem 1.4 (Spectral Error Separation & Super-Polynomial Decay for Smooth Windows).** Writing $E(P_L, s) - D(c) = [E(P_L, s) - D(P_L)] + [D(P_L) - D(c)]$: for sharp rectangular windows, $D(P_L) - D(c) = O(L^{-2})$ without logarithmic loss, and this rate is sharp ($\limsup L^2(D(P_L) - D(c)) > 0$ while $\liminf = 0$); for real-valued smooth angular windows, $D(P_L^{(\psi)}) - D(c) = O_N(L^{-N})$ for every $N \ge 1$ while total energy stays uniformly $O(L^{-1})$.
5. **Theorem 1.5 (Single-Phase & Dual-Phase Continuous Frequency Scan).** Explicit cosine/sine dual-phase profiles cancel $+\tau/-\tau$ cross-terms identically at every prime-power lag, yielding uniformly for all $\tau \in [-T, T]$ (including $\tau = 0$) and all $t_0 > 0$:
   $$0 \;\le\; S_{L,m}(\tau; t_0) - \sum_{u \in Z_m} r_m(u)\operatorname{sinc}^2\!\left(\frac{L(u-\tau)}{2}\right) \;\le\; \frac{C_{E,m,T}}{L}.$$
6. **Theorem 1.6 (Recovery of Zero Counting & Second-Order Multiplicity Measures).** From the dual-phase scan, we establish thresholded first-order recovery of $\sum r_m(u)\delta_u$, threshold-free second-order recovery of $\sum r_m(u)^2\delta_u$, and a threshold-free varying-power ($p_L \downarrow 1^+$) first-order recovery, alongside an explicit analysis of the unthresholded linear integral obstruction.

---

## Repository Layout

```text
Spectral-Resolution-SIT/
├── paper/
│   ├── main.tex              # Full amsart LaTeX source (v2.0.0, 2,354 lines, 12 sections)
│   └── paper.pdf             # Compiled PDF
├── lean/
│   ├── lean-toolchain        # leanprover/lean4:v4.37.1
│   ├── lakefile.lean         # Zero-external-dependency offline build
│   ├── SpectralSIT.lean      # Library entry point
│   ├── SpectralSIT/
│   │   ├── Basic.lean                # Ordered fields, complex pairs, finite sums
│   │   ├── ConjugationGram.lean      # Involution J, Gram bijection on Fix(J), base shift
│   │   ├── BasisInvariance.lean      # Orthogonal invariance & explicit coordinate counterexample
│   │   ├── VariationalPrinciple.lean # Monotone sums, uniform squeezing, integer recovery
│   │   ├── V2Extensions.lean         # Non-attainment, error separation, dual-phase & Gram norm bounds
│   │   └── Audit.lean                # #print axioms audit for all 56 theorems
│   └── README.md             # Full inventory & raw axiom audit log
└── .github/workflows/ci.yml  # Automated Lean 4 + LaTeX PDF verification
```

---

## Reproducing Locally

### 1. Verify the Lean 4 Formalization (Zero External Dependencies)

Requires `elan` / Lean `v4.37.1`:

```bash
cd lean
lake clean
lake build
lake env lean SpectralSIT/Audit.lean
```

All **56 theorems** compile with 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, and depend only on standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 2. Compile the Paper PDF

Requires `tectonic` (or any standard LaTeX distribution with `amsart`):

```bash
cd paper
tectonic main.tex
```

---

## Citation

```bibtex
@misc{SpectralResolutionSIT2026,
  author       = {OpenAI and Gemini and omoriray},
  title        = {Spectral Resolution and a Variational Principle for Synthetic Arithmetic Intersection Energy},
  year         = {2026},
  month        = dec,
  version      = {2.0.0},
  howpublished = {\url{https://github.com/OmoriRay/Spectral-Resolution-SIT}}
}
```
