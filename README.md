# Spectral Resolution and a Variational Principle for Synthetic Arithmetic Intersection Energy

[![Paper PDF](https://img.shields.io/badge/paper-PDF%20v3.1.0-blue)](paper/paper.pdf)
[![Lean 4 Abstract](https://img.shields.io/badge/Lean%204%20(Abstract)-56%20theorems-blueviolet)](lean/)
[![Lean 4 Mathlib4](https://img.shields.io/badge/Lean%204%20(Mathlib4%20ℝ)-17%20theorems-brightgreen)](lean-analysis/)

This repository contains the **v3.1.0** mathematical preprint and a **two-tier Lean 4 formalization** (56 zero-dependency abstract theorems + 17 Mathlib4 real-analysis theorems over $\mathbb{R}$ and $\mathbb{C}$, **73 audited theorems in total**) extending the **synthetic intersection theory (SIT)** framework introduced in the December 19, 2026 OpenAI preprint *The Riemann hypothesis for elliptic curves over $\mathbb{Q}$ and their symmetric powers*.

> **Two-Part Unconditionality & Dependency Notice.**
> - **Part I** of `paper/paper.pdf` is **100% UNCONDITIONAL** (zero dependency on the December 19, 2026 OpenAI RH manuscript; only standard harmonic analysis, Beurling sampling, and elementary calculus).
> - **Part II** instantiates Part I for non-CM elliptic curves $E/\mathbb{Q}$ and their symmetric powers **conditionally** on the explicitly catalogued inputs from the December 19, 2026 RH manuscript (`openai/math`, Family 386) and classical automorphy/RH zero-counting inputs (Newton–Thorne, Carneiro–Chandee–Milinovich).
> - Both Lean 4 packages (`lean/` and `lean-analysis/`) have **zero `sorry`**, **zero `admit`**, and **zero custom `axiom`** (only standard Lean kernel axioms `propext`, `Classical.choice`, `Quot.sound`).

---

## Main Results (`paper/paper.pdf` — v3.1.0, 4,078 lines)

### Part I: Unconditional Harmonic-Analytic & Variational Framework
Formulated for any discrete symmetric spectrum $(Z, r)$ and any nonnegative energy functional satisfying explicit spectral-lower-bound / scan-upper-bound axioms:
1. **Theorem I.1 (Sampling, Strict Bounded-Support Energy Gap & Non-Attainment).** Proved via both Beurling sampling and an independent self-contained elementary sampling proof robust under arbitrary finite deletions: any nonzero constraint vector $c$ enforces a strict energy gap $E(P) \ge D(c) + \kappa_A \|c\|^2$ on time-support diameter $\le A$, ruling out compactly supported minimizers and forcing minimizing-sequence diameters to $\infty$.
2. **Theorem I.2 (Spectral Error Separation).** Sharp rectangular windows have spectral error $O(L^{-2})$ without logarithmic loss (optimal: $\limsup > 0$ and $\liminf = 0$), whereas real-valued smooth angular windows achieve super-polynomial spectral decay $O_N(L^{-N})$ for every $N \ge 1$.
3. **Theorem I.3 (Abstract Dual-Phase Measure Recovery).** Establishes thresholded first-order recovery of $\sum r(u)\delta_u$, threshold-free second-order recovery of $\sum r(u)^2\delta_u$, threshold-free varying-power ($p_L \downarrow 1^+$) first-order recovery, smooth-window $L^2$ normalization $L/(2\pi n_v)$, and the exact necessary-and-sufficient criterion for unthresholded first-order recovery.

### Part II: Arithmetic Instantiation in Synthetic Intersection Theory & B2 Comparison
Instantiated for any non-CM elliptic curve $E/\mathbb{Q}$ and all symmetric powers $\operatorname{Sym}^m E$ ($m \ge 1$):
4. **Infinite-Series Peter–Weyl Spectral Lower Bound & Exact Spectral Variational Principle** (uniformly in $t_0 > 0$, with exact finite-constraint realization).
5. **Single-Phase & Uniform Dual-Phase Scan across $\tau = 0$**, recovering noncentral zero multiplicities $r_m(\tau)$ and zero-counting / second-order multiplicity measures.
6. **Full-Spectrum Weil Comparison, Partition Barrier (B2) & Growing-Band Uniform Scan (Corollary G):** Explicit $1/L$ first-order coefficients (with strictly positive scalar base coefficient $-g_0(0) > 0$), strengthened $O(\log(2+V)/L)$ bound, two-sided logarithmic law for short-band costs, $\Omega(1/L)$ barrier for all admissible geometric upper bounds $U_{\mathcal{J}}(P_L) - D(P_L)$ (clearly distinguished from true energy $E(P_L, s) - D(P_L)$), exact geometric criterion for unthresholded first-order recovery, and the **sub-exponential growing-band uniform dual-phase scan** $0 \le S_{L,m}(\tau; s) - M_{L,m}(\tau) \ll_{E,m} \frac{\log(2+|\tau|)}{L}$ for all $L \ge 1, \tau \in \mathbb{R}, s > 0$ (uniform convergence on $|\tau| \le T_L$ whenever $\log(2+T_L) = o(L)$, e.g. $T_L = e^{\sqrt{L}}$).
7. **Journal-Ready Transparency (`Methodology and AI Assistance Disclosure`):** Includes a dedicated disclosure subsection aligned with the December 2026 London Mathematical Society (TLMS) AI publication policy, plus a separate human-authorship submission template `paper/tlms-submission.tex`.

---

## Repository Layout

```text
Spectral-Resolution-SIT/
├── paper/
│   ├── main.tex              # Full amsart LaTeX source (v3.1.0, 4,078 lines, public edition)
│   ├── tlms-submission.tex   # Journal submission template (human-author placeholder + LMS/Elsevier AI disclosure)
│   └── paper.pdf             # Compiled PDF
├── lean/                     # Tier 1: Zero-dependency Lean 4.37.1 abstract architecture (56 theorems)
│   ├── SpectralSIT/
│   │   ├── Basic.lean
│   │   ├── ConjugationGram.lean
│   │   ├── BasisInvariance.lean
│   │   ├── VariationalPrinciple.lean
│   │   ├── V2Extensions.lean
│   │   └── Audit.lean
│   └── README.md
├── lean-analysis/            # Tier 2: Mathlib4 real-analysis proofs over ℝ and ℂ (17 theorems)
│   ├── SpectralSITAnalysis/
│   │   ├── DualPhaseSinc.lean            # Real cos/sin lag cancellation & continuous sinc bounds
│   │   ├── VaryingPower.lean             # Real Filter.Tendsto limits for p_L -> 1+ recovery
│   │   ├── SmoothWindowCauchySchwarz.lean # Real intervalIntegral Cauchy-Schwarz & Fourier L^2 bridge
│   │   └── Audit.lean
│   └── README.md
└── .github/workflows/ci.yml  # Automated Lean 4 (abstract + Mathlib4) & LaTeX PDF CI
```

---

## Reproducing Locally

### 1. Verify Tier 1 Lean 4 (Zero External Dependencies — 56 Theorems)

```bash
cd lean
lake clean && lake build
lake env lean SpectralSIT/Audit.lean
```

### 2. Verify Tier 2 Lean 4 (Mathlib4 Real Analysis over $\mathbb{R}/\mathbb{C}$ — 17 Theorems)

```bash
cd lean-analysis
lake exe cache get
lake build
lake env lean SpectralSITAnalysis/Audit.lean
```

### 3. Compile the Paper PDF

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
  version      = {3.1.0},
  howpublished = {\url{https://github.com/OmoriRay/Spectral-Resolution-SIT}}
}
```
