# A central-band prime distribution estimate in Lean 4

**Release date 2026-12-28 · Conditional formalization · Lean 4.33.1**

The project proves a reduction of a moving-residue prime distribution estimate $M_X=o(1)$ to **15 explicitly quantified mathematical inputs**. The main result is [`MXRelease.mx_zero`](src/DirectGap.lean). The [original endpoint `MX96.mx_zero`](src/Final96.lean) and its full dependency closure are retained.

**Scope.** Lean checks the implication from the listed inputs. The repository does not prove all 15 inputs. A literature match is a mathematical argument outside the Lean kernel. The result concerns the central band only. No theorem here establishes the binary Goldbach conjecture.

- [Read the 15-input audit](docs/EXTERNAL_THEOREMS.md) for theorem numbers, conventions, restrictions and remaining verification work.
- [Check the exact Lean statements and validation record](docs/CHECKS.md).
- [View the source manifest](scripts/sources.sha256) and [third-party attribution](third_party/README.md).

## Quantitative bound · 2026-12-28

[Theorem `MXPaper.quantitative`](Quantitative20261228/Rate.lean#L61) gives $L^{1/10}|M_X|\le G(H)$ with $G(H)\to 252/s_0$ under the same 15 inputs. The bound is uniform over all shifts and modulus masks in the stated range. See the [proof and verification instructions](Quantitative20261228/README.md). After the base build, run `lake env lean Quantitative20261228/Rate.lean`.

## Petersson normalization supplement · 2026-12-28

[The calibration proofs](Petersson20261228/ColumnCalibration.lean) give the exact coefficient $4\pi\Gamma(k-1)\sqrt{mn}$ on the same holomorphic rows as the spectral construction. They also give the two quadratic-form conversion factors. The new endpoint `MXPaper.mx_zero_calibrated` uses a provably equivalent form of input 7. The [supplement](Petersson20261228/README.md) explains the calculation and its scope. After the base build, run `lake env python Petersson20261228/verify.py` to compile and replay these additions.

## What tends to zero

Take integers $H\to\infty$ and any integer-valued sequence $X=X(H)$ with $H\le X<2H$ eventually. All sums at a given $H$ use that **same** $X$. There is no average over shifts.

Put $L=\log(2H)$ and fix a real bandwidth parameter $b$. Let $\mathcal Q$ consist of cube-free integers $2\le q\le H$ coprime to $X$ with $|\log q-L/2|\le b\log L$. For a fixed $s_0>0$ write

$$
S(X)=s_0\prod_{\substack{p\mid X\\p>2,\ p\ {\rm prime}}}\frac{p-1}{p-2},
\qquad w_H(q)=\mu(q)m_H(q)\mathbf 1_{\mathcal B_H}(q).
$$

Here $|m_H(q)|\le1$ and the mask set $\mathcal B_H$ may vary with $H$. Fix a real function $\Phi$ equal to $1/2$ throughout a fixed positive-radius neighborhood of $1/2$. Let $\varphi$ denote Euler's totient. The conditional conclusion is

$$
\begin{aligned}
M_X={}&\frac{6}{HS(X)}\sum_{q\in\mathcal Q}w_H(q)
\sum_{\substack{H/3<p\le H/2\\p\ {\rm prime}}}
\log p\,\log(X-p)\\
&\quad \times\left(\mathbf 1_{p\equiv X\bmod q}-\frac1{\varphi(q)}\right)
\Phi\!\left(\frac{\log q}{\log(X-p)}\right)
\ \longrightarrow\ 0 .
\end{aligned}
$$

The definitions are [`MX.original`](src/Plateau.lean), [`MX48.moduli`](src/Finite48.lean), [`MX.coeff` and `primeError`](src/Central.lean) and [`MX.singular`](src/Limit.lean). In particular, the comparison term for primes in this expression is $1/\varphi(q)$.

## How the reduction works

1. The plateau and finite summation arguments reduce the weighted central band to estimates for counts with variable endpoints. The shifts, permitted moduli and coefficient bounds stay explicit.
2. The convolution and sieve steps separate free divisor sums from constrained records. The argument uses a short-prime dispersion estimate, a decomposition by the number of factors and error budgets for truncation and regrouping. See [`Paper83`](src/Paper83.lean), [`Sieve89`](src/Sieve89.lean) and [`Laws89`](src/Laws89.lean).
3. The spectral part builds a common family for both scalar trace identities and the single-column large sieve. It tracks the oldspace, the continuous contribution and the normalization of the two discrete branches. See [`Frame96`](src/Frame96.lean), [`Scalar96`](src/Scalar96.lean) and [`Column96`](src/Column96.lean).
4. [`MXRelease.common`](src/DirectGap.lean) supplies this family before the final application of [`MX95.mx_zero`](src/Direct95.lean). The final six distribution hypotheses are still visible in the result.

### Why there are two endpoints

The original theorem assumes [`MX95.Fourth`](src/Lift95.lean), a package with simultaneous analytic continuation and moment requirements for twists of individual components. We did not establish that entire package by citation. The release endpoint takes the classical **cuspidal spectral gap** $\lambda\ge975/4096$ directly in its restricted range. [`gap_of_fourth`](src/DirectGap.lean) proves the implication from the old input to the new one. The other 14 analytic inputs are unchanged. Both endpoints remain conditional.

## Reproduce

Use Git, [elan](https://github.com/leanprover/elan), Python 3.11 or later, and network access for the pinned Lean and Lake dependencies. Run the following from a shell with `lake` on the path.

```sh
git clone https://github.com/dancingghost-peng/mx-central-band-lean.git
cd mx-central-band-lean
python scripts/check.py
python scripts/reproduce.py
```

The second script obtains the mathlib cache, runs `lake build MX`, checks both printed theorem types and axiom lists, and replays project declarations using Lean's kernel. A first build of the 1,708 source modules can take many hours. Use `--no-cache` to build dependencies without the cache download, or `--verify-only` after a successful build. Keep [the lockfile](lake-manifest.json) unchanged. No local research directory, paper download or private Lean package is required.

The release check used an existing compiled dependency closure, targeted source recompilation and full project kernel replay. A complete cold source rebuild was **not** performed for this snapshot. See [the verification record](docs/CHECKS.md) before interpreting this result.
