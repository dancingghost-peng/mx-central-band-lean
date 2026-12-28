# Uniform rate for the central band

**2026-12-28 · Lean 4.33.1 · Conditional on the [15 analytic inputs](../docs/EXTERNAL_THEOREMS.md)**

[Theorem `MXPaper.quantitative`](Rate.lean#L61) is the quantitative reduction in *Primes in a central band of moduli with a moving residue*. It uses the same hypotheses as [`MXRelease.mx_zero`](../src/DirectGap.lean), including the direct cuspidal gap.

Fix the bandwidth, a positive normalization constant $s_0$ and a test function equal to $1/2$ on a fixed neighborhood of $1/2$. Write $L=\log(2H)$. There exists a single function $G$ such that

$$
L^{1/10}|M_X|\le G(H),\qquad \lim_{H\to\infty}G(H)=\frac{252}{s_0}.
$$

For every sufficiently large integer $H$, the bound holds for every integer $H\le X<2H$, every real modulus weight bounded in absolute value by one and every allowed mask. Both the function and the threshold are chosen before the shift and weights. The constant $252/s_0$ is the limit of the upper bound. The theorem makes no claim of a main term for the discrepancy.

## Proof

The proof keeps the explicit bounds for the first three convolution powers, the fourth power and the last three powers. It multiplies them by $L^{1/10}$ and uses `remainder_limit` to evaluate the surviving fourth-power contribution. All other terms tend to zero. The proof introduces no additional analytic hypothesis.

## Verification

After the [base build](../README.md#reproduce), run this command from the repository root.

```sh
lake env lean Quantitative20261228/Rate.lean
```

The file imports `DirectGap` and prints the theorem type and its axiom dependencies. The expected list is `propext`, `Classical.choice` and `Quot.sound`. The analytic inputs appear in the theorem type. This supplement is checked separately from the base manifest of 1,708 modules.

The source matches the paper archive byte for byte. Its SHA-256 digest is `61eb3c446c6e82a9678a1d41bfde86489de7db8068fb0746d06dd7d2fc6094ad`. The revision cited in the file header identifies the original base build. The release check reused the compiled base modules.
