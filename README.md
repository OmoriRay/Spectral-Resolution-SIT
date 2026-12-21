# Spectral Resolution and a Variational Principle for Synthetic Arithmetic Intersection Energy

[![Paper PDF](https://img.shields.io/badge/paper-PDF-blue)](paper/paper.pdf)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1-blueviolet)](lean/)

This repository contains a mathematical preprint and a self-contained Lean 4 formalization extending the **synthetic intersection theory (SIT)** framework introduced in the December 19, 2026 OpenAI preprint *The Riemann hypothesis for elliptic curves over $\mathbb{Q}$ and their symmetric powers*.

> **Conditionality Notice.** All arithmetic consequences in the paper are proved **conditionally** on the explicitly catalogued black-box inputs from the December 19, 2026 RH manuscript (`openai/math`, Family 386). The Lean 4 package formally verifies the abstract algebraic, orthogonal-invariance, Gram-surjectivity, variational-squeezing, and integer-multiplicity-recovery architecture with **zero `sorry`**, **zero `admit`**, and **zero custom `axiom`** (all upstream analytic inputs are passed as explicit structure hypotheses).

---

## Main Results (`paper/paper.pdf`)

Let $E/\mathbb{Q}$ be a non-CM elliptic curve, and fix the full restriction system and cofinite good prime set from the RH manuscript. For any regular profile $P$, write $f_P(t,\gamma) = e^{t/2} P(t,\gamma)$, let $Z_m \subset \mathbb{R}$ be the set of critical-line zero ordinates of $\Lambda(\operatorname{Sym}^m E, s)$ with multiplicities $r_m(u)$, and let $z^P_{mk,u}$ be the Fourier coefficients of the Peter–Weyl matrix projections of $f_P$ in a fixed orthonormal basis adapted to $\operatorname{Sym}^m$ ($d_m = m+1$).

1. **Theorem 1.1 (Infinite-Series Peter–Weyl Spectral Lower Bound).** For every regular profile $P$ and every $t_0 > 0$,
   $$E(P, t_0) \;\ge\; \sum_{m \ge 1} \sum_{u \in Z_m} \frac{r_m(u)}{2(m+1)} \sum_{k=1}^{(m+1)^2} |z^P_{mk,u}|^2 \;\ge\; \sum_{m \ge 1} \sum_{u \in Z_m} \frac{r_m(u)}{2(m+1)} |\widehat{a}_m(u)|^2.$$
2. **Theorem 1.2 (Exact Spectral Variational Principle).** For any finite symmetric frequency set $F$ and conjugate-symmetric complex constraints $c_{mk,-u} = \overline{c_{mk,u}}$, there exist nonnegative regular profiles achieving the constraints **exactly**, and uniformly in $t_0 > 0$:
   $$\inf_{P \in \mathscr{C}(c)} E(P, t_0) \;=\; \inf_{P \in \mathscr{C}(c)} \sup_{s > 0} E(P, s) \;=\; \sum_{(m,u)\in F} \frac{r_m(u)}{2(m+1)} \sum_{k \in J_m} |c_{mk,u}|^2.$$
3. **Theorem 1.3 (Noncentral Zero Multiplicities via Oscillatory Intersection Waves).** For every $m \ge 1$ and $\tau \in \mathbb{R} \setminus \{0\}$, an explicit oscillatory profile $P_{L,\tau,m}$ recovers the noncentral multiplicity $r_m(\tau) = \operatorname{ord}_{s=(m+1)/2+i\tau} L(\operatorname{Sym}^m E, s)$ uniformly in $t_0 > 0$ with one-sided error:
   $$0 \;\le\; E(P_{L,\tau,m}, t_0) - r_m(\tau) \;\le\; \frac{C_{E,m,\tau}}{L}.$$

---

## Repository Layout

```text
Spectral-Resolution-SIT/
├── paper/
│   ├── main.tex              # Full amsart LaTeX source (1,116 lines)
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
│   │   └── Audit.lean                # #print axioms audit for all 46 theorems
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

All **46 theorems** compile with 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, and depend only on standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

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
  howpublished = {\url{https://github.com/OmoriRay/Spectral-Resolution-SIT}}
}
```
