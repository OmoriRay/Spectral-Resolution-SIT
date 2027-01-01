# Spectral Resolution and a Variational Principle for Synthetic Arithmetic Intersection Energy

[![Preprint source](https://img.shields.io/badge/source-main-blue)](paper/main.tex)
[![DOI v6.1.0](https://zenodo.org/badge/DOI/10.5281/zenodo.25860107.svg)](https://doi.org/10.5281/zenodo.25860107)
[![Lean 4](https://img.shields.io/badge/Lean%204-56%20abstract-blueviolet)](lean/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-27%20analysis-brightgreen)](lean-analysis/)

> **Reading Guide (Companion Papers):**
> - **Standalone Analytic Paper (v1.1.0, zero SIT dependency):** For the self-contained pure-analysis and classical analytic number theory results (exact bounded-Lipschitz discrepancy asymptotic for symmetric power $L$-function zeros, unconditional cross-kernel squared-scan criterion, and decoupled zero resolution under an explicit observation bound), see **[OmoriRay/Zero-Resolution-L-Functions](https://github.com/OmoriRay/Zero-Resolution-L-Functions)** ([DOI: 10.5281/zenodo.25526439](https://doi.org/10.5281/zenodo.25526439)).
> - **This Repository (Full Monograph + 83 Lean 4 Theorems):** Houses the complete self-contained Synthetic Intersection Theory (SIT) study (multi-band local exactness, full lattice submodularity, rotation-density rigidity, zero-transition asymptotics, and numerical interface obstructions) together with all **83 machine-verified Lean 4 + Mathlib4 theorems**.

**January 1, 2027 (v6.1.0).** Theorem I.6 and its conditional application
passed independent AI review. This is a preprint. The DOI badge identifies
the archived v6.1.0. The [reading edition](paper/paper.pdf)
([source](paper/main.tex)) and [submission template](paper/tlms-submission.pdf)
([source](paper/tlms-submission.tex)) share the mathematical text.

## Part I. Unconditional analysis

The hypotheses on the spectrum, trial profiles and observations are explicit.
This part has no dependence on the arithmetic construction or on a zero conjecture.

- Sampling after finite deletions gives a strict energy gap on bounded supports,
  non-attainment and divergence of minimizing support diameters. Exact
  interpolation separates rectangular spectral leakage of order $O(L^{-2})$
  from rapid decay for smooth windows.
- Dual phases recover the counting measure by thresholding or exponents tending
  to one, and squared multiplicities by squaring. The paper gives the window
  normalizations and an exact background criterion for linear recovery.
- For tests of amplitude at most one and Lipschitz constant at most $B$, the
  rectangular worst-case threshold error under Theorem I.4 is comparable to
  $\min(1,\sqrt{\epsilon})+\min(1,b\log(2+1/b))$, where $b=B/L$.
  The admissible Borel class includes the spectral scan itself. The threshold
  lower bound is a worst-case result.
- The squared sinc overlap is $F(z)=6(1-\operatorname{sinc}z)/z^2$ away from
  zero, with $F(0)=1$. It lies between $4w/5$ and $9w$ for
  $w(z)=\min(1,|z|^{-2})$ and $w(0)=1$. For any finite positive weights,
  negligible normalized off-diagonal weight is equivalent to negligible pair
  mass within $R/L$ for every fixed $R>0$. Theorem I.5 gives both directions
  of squared recovery, with explicit edge and background hypotheses.

- Theorem I.6 treats a separate observation model. Given powers 2 through
  $N$ of a complex spectrum summed with integer multiplicities, a separated
  head of radii $a$ to $b<1$, and a smaller tail of bounded total modulus,
  the minimax matching error satisfies $\log R_N(0)=-N\log N+O(N)$.
  For uniform error $\varepsilon$, put $u=\log(1/\varepsilon)$. When
  $N\ge 2u/\log u$, $\log(R_N(\varepsilon)/\varepsilon)$ is asymptotic
  to $\log(1/a)u/\log u$. The exponential constants in the finite bounds
  remain separated. This theorem is outside the Lean inventory.

## Part II. Conditional arithmetic results

The finite-trace application requires separately certified corrected
intersections, error and spectral bounds. Recovering labels requires
quantitative inversion. Arithmetic orders require restriction and divisor
inputs. No arithmetic lower bound follows from the abstract examples.

The application to a non-CM elliptic curve over the rationals and its symmetric
powers uses the analytic and critical-line inputs listed in the paper.
The energy results also assume the specified restriction and degree rules of
the December 19, 2026 OpenAI manuscript on synthetic intersection theory (SIT).
The upstream construction and critical-line claims remain external inputs.

- The Peter--Weyl bound and exact spectral variational principle cover finite
  prescriptions. The augmented lower bound adds half the scalar zeta spectrum
  at every positive excess width. Relative scalar modulation of order
  $L^{-1/2}$ realizes a true $\Theta(1/L)$ remainder outside the constant
  scalar base class of Theorem C.
- Corollary G bounds the dual-phase scan error by
  $O_{E,m}(\log(2+|\tau|)/L)$ uniformly in width. The appendix retains the
  compact-band proof under weaker inputs.
- Write $A=\log(2+T)$. The normalized error between the counting measure
  and continuous mean density vanishes exactly for $B=o(A)$. For
  $1\le B=o(A)$ it is asymptotic to $2(B/A)\sqrt{\log(A/B)}/(d_m\sqrt{\pi})$. Thresholded
  scans still recover at $B\asymp A$ when $A=o(L)$, separating the measures
  at mean spacing. Squared recovery is equivalent to $B=o(L)$ and negligible
  normalized off-diagonal pair weight. The latter already forces $A=o(L)$.
- The Weil comparison gives signed coefficients. Short-band costs satisfy
  a two-sided logarithmic law, and admissible partition upper bounds retain
  a barrier of order $1/L$. The common-slot identity gives full lattice
  submodularity of $J$. Designated local defects can fall strictly short of
  total degree loss. The optimal ratio $J(P)/\|f_P\|_2^2$ has infimum
  $c_{\mathrm{sc}}-A_0(0)$.
  Each prime-power rotation law has bounded density relative to its class
  average. Scalar curvature controls the weighted sum of excess density
  suprema and sharpens the scan bound. Scalar vanishing is equivalent to
  simultaneous spectral concentration and vanishing normalized residual
  along one sequence. A second criterion uses finite rectangle ranks.
- At infinite excess width the scalar limit extends to smooth windows.
  All three dual-phase classes have pointwise and local $L^1$ first-order
  limits. A positive scalar coefficient forces positive background near zero.
  A centered cosine reproduces the finite-length spectral and averaged prime
  expressions after doubling. The energy difference is $O(L^{-2})$ on
  compact frequency sets away from zero. The uniform transition formula at
  $\tau=\alpha/L$ characterizes first-order equivalence across zero.
- Numerical models can agree on all scalar and short-band costs and every
  finite rectangular scan on $|\tau|\le 3/2$ yet give opposite answers to
  unthresholded linear recovery. Equality at zero alone can miss a transition
  discrepancy. These examples concern numerical costs only.
  The scalar sign, almost-everywhere vanishing, equality at zero in SIT,
  general finite-width limits and optimality within Theorem C remain open.

## Formalization and reproduction

The two Lean 4 audit inventories cover **83 machine-verified theorems**.
The [abstract library](lean/README.md) has 56 results without external
dependencies. The [Mathlib4 library](lean-analysis/README.md) has 27 results,
including two [centered phase identities](lean-analysis/SpectralSITAnalysis/SinglePhaseCentered.lean) and
eight in [CrossKernelAndPairs.lean](lean-analysis/SpectralSITAnalysis/CrossKernelAndPairs.lean).
These are selected proofs. The full analytic arguments, SIT construction and
arithmetic hypotheses are outside this verification.

Run each group from the repository root with its pinned Lean toolchain.

```sh
(cd lean && lake build && lake env lean SpectralSIT/Audit.lean)
(cd lean-analysis && lake exe cache get && lake build && lake env lean SpectralSITAnalysis/Audit.lean)
```

To typeset the sources with a local TeX installation using Tectonic, run

```sh
python -B scripts/finite_moments.py -v
(cd paper && tectonic main.tex && cp main.pdf paper.pdf && tectonic tlms-submission.tex)
```

The standard-library tests check exact Newton sums, the Wronskian,
root disks and tail interpolation. They include mutations of a coefficient,
a disk and an annihilating polynomial. They check finite instances only.

The journal template requires human authorship details and review of the
methodology disclosure before submission.

## Citation for v6.1.0

```bibtex
@misc{SpectralResolutionSIT2027,
  author       = {OpenAI and Gemini and omoriray},
  title        = {Spectral Resolution and a Variational Principle for Synthetic Arithmetic Intersection Energy},
  year         = {2027},
  month        = jan,
  version      = {6.1.0},
  doi          = {10.5281/zenodo.25860107},
  howpublished = {\url{https://github.com/OmoriRay/Spectral-Resolution-SIT}}
}
```
