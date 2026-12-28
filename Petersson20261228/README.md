# Petersson normalization on the common spectral family

**2026-12-28 · Lean 4.33.1 · Supplement to f38541c**

[ColumnCalibration.lean](ColumnCalibration.lean) uses the existing Fourier projection on a valid physical family. It derives an exact identity for each positive pair of indices, including rows with zero Fourier coefficients. The parameters of the two columns belong to the same vector.

For a holomorphic row of weight $k$, write $B_i(n)$ and $D_i(n)$ for the Blomer–Khan and Drappeau columns. The coefficient of $e(nz)$ is

$$
a_i(n)=\sqrt{2\pi^2/\Gamma(k)}(4\pi n)^{(k-1)/2}B_i(n)
      =(4\pi n)^{k/2}D_i(n).
$$

Consequently the exact Petersson summand is

$$
\frac{2\pi^2}{k-1} B_i(m)\overline{B_i(n)}
=4\pi\Gamma(k-1)\sqrt{mn}\,D_i(m)\overline{D_i(n)}.
$$

This follows by multiplying the two column identities and using $\Gamma(k)=(k-1)\Gamma(k-1)$. The factor $\pi$ stays in the equality. We use [Blomer–Khan (3.16)](https://arxiv.org/pdf/1706.01245#page=12) for the classical trace formula and [Drappeau (4.23)–(4.24)](https://arxiv.org/pdf/1504.05549#page=14) for the discrete inequalities. We do not invoke (4.26). This is a clarification of our normalization. It makes no claim of a correction issued by the authors.

## Lean statements

In namespace `MXPaper`, the lemmas have the following scope.

| Declaration | Result |
| --- | --- |
| `petersson_row` | The row identity above follows from the common Fourier projection. |
| `petersson_block` and `physical_block` | Sum over any finite fixed-weight block, including one on the physical family certified by the original spectral construction. |
| `mass_eq` | For arbitrary complex test coefficients the complete BK square sum equals the Drappeau quadratic form times $2/\pi$ on the holomorphic branch and $2$ on the Maaß branch. |
| `sieve_iff` | The calibrated real-coefficient sieve and `MX96.DrReal` imply each other. Both keep one constant before the level, branch, basis and all window parameters. |
| `mx_zero_calibrated` | The conditional limit follows in calibrated coordinates. The seventh input has an equivalent formulation. All other inputs remain unchanged. |

The algebraic identities do not formalize the classical trace formula or prove the large sieve. The inequality can absorb a fixed constant without introducing a power of the level, weight or height.

## Verification

From the [repository](https://github.com/dancingghost-peng/mx-central-band-lean) root after the base build, run

```sh
python scripts/check.py
lake env python Petersson20261228/verify.py
```

The second command compiles the extension in a temporary directory and replays its declarations against the existing imports. The base manifest continues to cover exactly the original 1,708 modules. The supplement has its own check. The local run on 2026-12-28 replayed 17 constant records. Six axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The analytic assumptions remain arguments to the limit theorem. This run reused the compiled imports.
