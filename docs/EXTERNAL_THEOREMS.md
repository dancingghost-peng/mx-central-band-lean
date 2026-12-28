# Audit of the fifteen mathematical inputs

**2026-12-28.** This is an applicability review of the hypotheses of [`MX96.mx_zero`](../src/Final96.lean) and [`MXRelease.mx_zero`](../src/DirectGap.lean). The numbering follows their argument order. Slot 3 has two alternatives. Each theorem takes fifteen propositions.

A **direct specialization** restricts a cited statement to the indicated range. A **translation** also needs a change of variables, basis, normalization or quantifiers. These judgments are on paper. None of the fifteen arguments is removed by a bibliography entry. In particular, the classical theorem statements and the interpretation of Lean objects as their mathematical counterparts are outside the machine-checked implication.

| Slot | Original input | Release review |
|---|---|---|
| 1 | `MX90.DeligneStatement` | Translation from primitive forms through the oldspace |
| 2 | `MX90.Satake` | Translation from unramified local parameters |
| 3 | `MX95.Fourth` | Full package unresolved. Release uses `MXRelease.CuspGap` directly |
| 4 | `MX96.BK14` | Forward scalar trace formula, with basis and measure checks |
| 5 | `MX96.BK19` | Reverse scalar trace formula, both signs |
| 6 | `MX96.KI` | Direct special-function identity |
| 7 | `MX96.DrReal` | Discrete large sieve, real coefficients, calibrated columns |
| 8 | `MX19.Estimate.Spec.Weil42` | Classical exact Kloosterman bound |
| 9 | `MX96.Tail` | Explicit reciprocal zeta estimate |
| 10 | `MX90.Large` | Multiplicative large sieve with the specified constant |
| 11 | `MX90.Walfisz` | Common unit-class main term |
| 12 | `MX83.Positive83` | Assing–Blomer–Li with an unrestricted positive shift |
| 13 | `MX90.IntervalBT` | Brun–Titchmarsh on a translated interval |
| 14 | `MX89.PV` | Free binary divisor sums in unit classes |
| 15 | `MX89.HB` | Sum of maxima for free ternary divisor sums |

## 1. Deligne at the good primes

[`Final90`](../src/Final90.lean) allows nonzero level $N$, integral weight $k\ge2$, trivial character and a cusp form with $a_1=1$. The recurrence at every $p\nmid N$ is the Fourier coefficient equation for $T_p f=c_p f$. At $n=1$ it gives $c_p=a_p$. The constant coefficient vanishes.

[Deligne, *La conjecture de Weil I*, Theorem 8.2](https://www.numdam.org/item/PMIHES_1974__43__273_0.pdf) gives the bound for primitive forms. To apply it here one also uses the classical newform decomposition, e.g. [Atkin–Lehner, *Hecke operators on Γ₀(m)*](https://doi.org/10.1007/BF01359701). On a translate from lower level with degeneracy factor dividing $N$, the good Hecke action commutes with the translation. Project onto a nonzero primitive summand. Its good eigenvalues equal those of $f$, even if several translates occur. This gives $|a_p|\le 2p^{(k-1)/2}$. The abstraction needs this extension beyond the primitive case.

## 2. Finite-place Satake bounds

[`Root90`](../src/Root90.lean) uses a nonzero, continuous, square-integrable, weight-zero cusp eigenfunction at square-free level. It requires a positive Laplace eigenvalue, vanishing zero modes at every cusp and simultaneous good Hecke eigenvalues. The unscaled sum of the $p+1$ translates equals $\sqrt p\,\ell_p f$. Hence the unitary polynomial is $T^2-\ell_p T+1$.

Apply [Kim–Sarnak, Appendix 2 to Kim, Proposition 2](https://doi.org/10.1090/S0894-0347-02-00410-1) to a cuspidal constituent with the given good eigenvalues. At each unramified prime the two roots have modulus at most $p^{7/64}$. For an oldvector or a repeated eigenvalue, project onto a nonzero simultaneous component. The tuple is preserved. No bad-prime estimate is inferred from this. The identification with the classical automorphic representation stays external.

## 3. The original Fourth hypothesis and the direct gap

**Finding.** A citation of the numerical Kim–Sarnak bound alone does not supply [`MX95.Fourth`](../src/Lift95.lean). That proposition asks for a family of witnesses. It is deliberately retained only on the historical path.

Write $s=\sqrt{1/4-\lambda}$ for an exceptional cuspidal eigenfunction. The original interface requires a partition, with multiplicities, of $4s,2s,0,-2s,-4s$ into parameters of components of ranks $d\le5$. Their real parts are below $1/2$ and are zero in rank one. For each component **the same** function $L(q,\psi)$ must serve both of these purposes.

* For every sufficiently large prime $q$ and every even primitive $\psi$, [`Completion`](../src/Arch95.lean) requires entire finite and completed functions linked on $\Re z>1$ by the reciprocal of $\prod_{i\le j}\Gamma_{\mathbb R}(z-\mu_i-\mu_j)$. In comparing local conventions one must reverse parameter signs if the source uses plus signs.
* For $d\ge2$, [`Moment`](../src/Arch95.lean) requires, for every fixed $0<\beta<1$ and $\epsilon>0$,

$$
\left|\sum_{\substack{Q\le q\le 2Q\\q\ {\rm prime}}}
\sum_{\chi\bmod q,\ \chi^2\ne1}L(q,\chi^2)(\beta)
-\sum_{\substack{Q\le q\le 2Q\\q\ {\rm prime}}}q\right|
\ll_{\beta,\epsilon,\mathrm{component}}
Q^{1+(d(d+1)/2+1)(1-\beta)/2+\epsilon}.
$$

[Kim–Sarnak, Appendix 2, Propositions 1–3 and the moment argument](https://doi.org/10.1090/S0894-0347-02-00410-1) distinguish a convergence hypothesis, the symmetric fourth lift and the analytic properties of twists. [Text consulted for the appendix](https://www.academia.edu/48261426/Functoriality_for_the_exterior_square_of_operatorname_GL_4_and_the_symmetric_fourth_of_operatorname_GL_2_). For an odd prime, a nontrivial even character is a square, and the two square roots must be counted with their actual multiplicity. For $\chi^2\ne1$ the square is primitive. At an unramified place the inertia character of the twist differs from that of its dual, which explains the exclusion of the two exceptional characters. Finitely many ramified primes can be removed by increasing the threshold. This check alone does not give the moment. The special rank-five argument cannot be applied to arbitrary degree-five data. The noncuspidal case needs compatible components, archimedean factors and twist completions as well. We leave the full simultaneous construction open.

The formal deduction [`ks_cusp`](../src/Lift95.lean) takes the component containing $4s$. If $8s>7/8$, unitarity gives $8s<1$. The gamma factor forces a common zero at $\beta=8s$, whereas the exponent in the moment is strictly below 2 for sufficiently small $\epsilon$. The lower bound for [the prime mass](../src/Mass95.lean) contradicts this. Hence $\lambda\ge1/4-(7/64)^2=975/4096$.

**Release choice.** [`CuspGap`](../src/DirectGap.lean) uses just the spectral corollary of [Kim–Sarnak, Appendix 2, Proposition 2](https://doi.org/10.1090/S0894-0347-02-00410-1). It applies to [`Exceptional` and `ZeroModes`](../src/End90.lean) at square-free level. The Laplacian is $-y^2(\partial_x^2+\partial_y^2)$. The period $N$ at an integral cusp representative is a multiple of its cusp width, so vanishing over $N$ detects its constant mode. Only $0<\lambda<1/4$ is queried. The proof handles $\lambda\ge1/4$ directly and never requests a gap on a residual space. [`gap_of_fourth`](../src/DirectGap.lean) proves the direction from `Fourth` to `CuspGap`. No reverse implication is used.

## 4–5. The two scalar Kuznetsov identities

[`Scalar96`](../src/Scalar96.lean) requests the ordinary spectral-height limits in [Blomer–Khan, Section 3, (3.14)–(3.15) and (3.19)–(3.20)](https://arxiv.org/pdf/1706.01245#page=11). Both apply at square-free level $N$, trivial nebentypus, cusp infinity and positive column indices $x,y$. Check [the author's corrections, pp. 7 and 10](https://www.math.uni-bonn.de/people/blomer/corrections.pdf#page=10) when specializing the formulas.

* The forward test in [`Tests42`](../src/Tests42.lean) is even and holomorphic for $|\Im t|<3/4$, with cubic decay on $|\Im t|\le2/3$. Include the diagonal exactly when $x=y$. The forward geometric sum is over positive moduli divisible by $N$.
* The reverse test is $C^3$ on the positive real line with compact support there. The geometric argument is $\sqrt{xy}/c$, with $4\pi$ in the Bessel convention. Use both signs, placing reflection on the first column. The reverse identity has no additional diagonal. The holomorphic transform contributes only to the positive sign.
* The corrected restriction $c_\chi\mid M\mid N/c_\chi$ forces $c_\chi^2\mid N$. Only the trivial primitive character survives, but **every** divisor $M\mid N$ remains. This simplification fails for general nonsquare-free levels. Keep the good-prime restriction in the oldform coefficient $\beta(c)=\sum_{b\mid c,(b,N_0)=1}\mu^2(b)/b$ with primitive level $N_0$.
* On the continuous side, use the zeta factor with the primes of $N$ removed and the measure $dt/(2\pi)$. At $t=0$ the reciprocal is extended by zero. [`Lines96`](../src/Lines96.lean) handles the applications to the project's tests. A claim of absolute integrability for every enlarged test class is not needed as a separate exported Lean result.

[`Family.Valid`](../src/Frame96.lean) uses the actual unnormalized Petersson integral, the Gram matrix, completeness by orthogonal complements, spectral cutoffs and reflection. Keep the full oldspace. Sums of paired columns on a complete block are invariant under unitary change of basis within that block. This is why the published scalar identities can be compared to a formula for a supplied physical family. The specialization to all such families remains an explicit hypothesis. The formal construction [`common`](../src/DirectGap.lean) chooses one family before specializing the trace and sieve statements.

## 6. Bessel connection

[`MX96.KI`](../src/Uniform96.lean) takes $x>0$, $\nu=2it$, $2t\ge1$. The order is nonintegral. Match the integral representation, the series at $x/2$ and the quotient $\pi(I_{-\nu}-I_\nu)/(2\sin\pi\nu)$ using [DLMF 10.32.9](https://dlmf.nist.gov/10.32.E9), [10.25.2](https://dlmf.nist.gov/10.25.E2) and [10.27.4](https://dlmf.nist.gov/10.27.E4). There is no division at $t=0$. The subsequent compact-kernel bound is a deduction.

## 7. Discrete large sieve

Use [Drappeau, Proposition 4.7, (4.23)–(4.24)](https://arxiv.org/pdf/1504.05549#page=14) with weight parameter zero, level $N$, conductor one and cusp infinity represented by $1/N$. The cusp parameter is $1/N$. [`DrReal`](../src/Column96.lean) takes positive columns $L<n\le2L$, $L\ge1/2$, $U\ge1$. The initial window can contain $1$. Include the imaginary Maaß spectrum in $|t|\le U$ and even holomorphic weights $2\le k\le U$. For every $\alpha>0$ the constant must precede the level, family, branch, height, column length and real coefficients. The cost is $U^2+L^{1+\alpha}/N$. Splitting complex coefficients costs at most a factor of two.

With Fourier coefficients $D_n$ in Drappeau's conventions, the squared BK coefficients are $2n|D_n|^2/\cosh(\pi t)$ and $(2/\pi)\Gamma(k)n|D_n|^2$ respectively. Use [the Whittaker identity](https://dlmf.nist.gov/13.18.E9) and the same row phase for both columns. Only the discrete large sieve is taken from Drappeau.

**Exact holomorphic normalization.** For the same row at $m,n>0$ we use

$$
\frac{2\pi^2}{k-1}B_i(m)\overline{B_i(n)}
=4\pi\Gamma(k-1)\sqrt{mn}\,D_i(m)\overline{D_i(n)}.
$$

[The Lean supplement](../Petersson20261228/README.md) proves this row identity, the fixed-weight sum and the exact conversion of both sieve energies. It specializes the block identity to the certified physical family. The classical equality uses [Blomer–Khan (3.16)](https://arxiv.org/pdf/1706.01245#page=12). We take the Fourier convention from [Drappeau (4.7) and the adjacent display](https://arxiv.org/pdf/1504.05549) and use only (4.23)–(4.24) as large sieve inequalities. Equation (4.26) is unused. Fixed factors enter the implicit constant only in inequalities. This comparison does not assert an author-issued erratum.

## 8–9. Exact Kloosterman bound and reciprocal zeta

[`Weil42`](../src/Aux42.lean) requires positive $x,y,c$ and the exact bound $\tau(c)\sqrt{c}\sqrt{(c,x,y)}$. [Goldfeld–Sarnak, (1.1)](https://www.math.columbia.edu/~goldfeld/Goldfeld-Sarnak1983.pdf#page=1) records the classical Weil–Estermann inequality with this constant. The sum is over units with the inverse in the other coordinate. Swapping the coordinates is inversion. For $c=1$ the bound is 1. No unspecified multiplicative constant is necessary.

[`Tail`](../src/Pole96.lean) uses [Leong, Corollary 4](https://arxiv.org/pdf/2405.04869#page=4) on the line $\sigma=1$ with $|t|\ge2$. The bound is $29.388\log |t|$. Use conjugation for the negative half-line. The local regularization at the pole and the compact interval argument are separate in Lean. The explicit numerical estimate is taken from the cited preprint.

## 10–11. Multiplicative large sieve and Siegel–Walfisz

[`Ranges90`](../src/Ranges90.lean) records the exact quantifiers.

**Large.** Use [Montgomery–Vaughan, *The large sieve*, Theorem 1, (1.4)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) on the reduced fractions of denominators at most $D$, including $0/1$. Different denominators have product at most $D(D-1)$. Fractions with the same denominator are separated by at least $1/D$, also on the circle. With $D\ge2$ the additive cost is at most $Z+D(D-1)\le Z+D^2-1$. The Gauss expansion for a primitive character gives the factor $1/d$ after squaring. Extending the character sum to all characters and applying finite orthogonality cancels $d/\varphi(d)$. Handle $d=1$ by the frequency zero. This yields the required inequality for $Z\ge1$ and arbitrary complex coefficients.

**Walfisz.** Use [Montgomery–Vaughan, *Multiplicative Number Theory I*, Chapter 11, Corollaries 11.19–11.20](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24). For each fixed $A>0$, take the counting form on $2\le d\le(\log u)^A$ with error $O_A(u/(\log u)^A)$. A common center may depend on $u,d$ but must precede the choice of unit class. Ineffectivity of the threshold is allowed. The reduction increases the exponent before requesting the downstream estimate.

## 12. Assing–Blomer–Li, Theorem 2.3

**Finding.** The positive-numerator statement in [`Paper83`](../src/Paper83.lean) agrees with the corrected length accounting in [Assing–Blomer–Li, *Uniform Titchmarsh divisor problems*, Theorem 2.3, pp. 4–5](https://arxiv.org/pdf/2005.13915#page=4), [journal record](https://doi.org/10.1016/j.aim.2021.108076). Use `MX83.Positive83` at the endpoint. Earlier exploratory definitions in `MX82` are not an alternative statement of this input.

| Published parameter | Substitution and check |
|---|---|
| $q,c_0,d_0$ | All equal to 1. Both auxiliary congruences are vacuous. This $q$ is distinct from the central-band modulus. |
| $a,N$ | $a=X>0$, $N=Y$. The theorem permits varying $a$ with its explicit loss. |
| $C,D,Y,R,S$ | Each at least 1. The site is stored as $(d,c)$ and the Lean block as $(1,D,C)$. |
| $b_{n,r,s}$ | Extend the finite array keyed by $(s,r,n)$ by zero. Require $0<n\le Y$, $R<r\le2R$, $S<s\le2S$. Extra restrictions $(r,s)=1$ and $(rs,X)=1$ are coefficient restrictions. |
| Inverse and phase | $(rd,sc)=1$ is tested inside the site sum. The Bézout coefficient `Nat.gcdA` represents the inverse of $rd$ modulo $sc$. The phase is $e(Xn\overline{rd}/(sc))$. |
| Compressed array | For $m\mid X^\infty$, $m\le2Y$, use $b_m(n,r,s)=b(mn,r,s)$. Dividing the last key coordinate on the divisible subarray is injective. |

**Cutoff check.** [`Shawl82`](../src/Shawl82.lean) and [`Rescale82`](../src/Rescale82.lean) use a fixed smooth bump supported in $[1.1,1.9]$ on each of $c/C,d/D$. The infinite site sum in [`KernelSum82`](../src/KernelSum82.lean) thus has finite support for each choice of lengths. To obtain a compact test on the full positive orthant, multiply by smooth functions of $r/R,s/S$ equal to one on $[1,2]$ and supported in $[1/2,3]$. In $n$, insert a fixed switch from 0 to 1 on $[1/2,1]$ and a scaled switch from 1 to 0 on $[Y,2Y]$. These changes leave every contributing integer term unchanged. Even for $Y=1$ the switches agree at the endpoint. A derivative of order $j$ costs $O_j(v^{-j})$ in its coordinate $v$ on the support, which implies the required $1-\epsilon_0$ derivative condition uniformly. Constants are independent of $X$ and the five lengths.

**Squared price.** With $\theta=7/64$, the factor after squaring the norm is $2\theta=7/32$. Apart from the small product loss, the exact budget is

$$
\begin{aligned}
&X^{7/32}\sum_{\substack{m\mid X^\infty\\m\le2Y}}
m^{7/32}\left[CS(RS+Y/m)(C+RD)+XSYR\right]\|b_m\|_2^2\\
&\qquad+\left[C^2DS\sqrt{R(RS+Y)}+D^2YR\right]\|b\|_2^2.
\end{aligned}
$$

Only the first length inside the brackets is compressed. In particular $XSYR$ retains $Y$ and the last term has **no divisor $S$**. Compare [`Published83`](../src/Published83.lean), [`Money82`](../src/Money82.lean) and [`Compress83`](../src/Compress83.lean). Choose the theorem's two small parameters so that the doubled exponent $2(\epsilon+O(\epsilon_0))$ is at most $10^{-5}$. This uses the uniform meaning of the published loss. Fix them before the lengths and absorb the constant into $C_0$. The product $XCDYRS$ is at least 1. The exponent in `Positive83` is therefore a squared loss. The reflection of the numerator and conjugation of coefficients are handled in `signed_input`. The signed estimate is derived from the positive one.

## 13. Brun–Titchmarsh

[Montgomery–Vaughan, Theorem 2, (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) applies to a unit class, $x>0$ and $y>d\ge1$. [`IntervalBT`](../src/Ranges90.lean) counts $(x,x+y]$ with the exact constant $2y/(\varphi(d)\log(y/d))$. Its dyadic use takes $x=J-1$, $y=J$. The shift is needed to get $[J,2J)$ on the integers.

## 14. Pongsriiam–Vaughan

[Theorem 1.1 of *The divisor function on residue classes I*](https://www.impan.pl/shop/publication/transaction/download/product/82214#page=2) applies for all $u\ge1$, $q\ge1$ and integer residues. In a unit class, each Ramanujan sum $c_r(a)$ with $r\mid q$ equals $c_r(1)$ by permutation of units. The main term is consequently common across unit classes. Take $\epsilon=1/1000$ for the uniform error $O((u^{1/3}+q^{1/2})u^{1/1000})$. Set the main term at endpoint zero separately to zero. [`PV`](../src/Laws89.lean) concerns the unrestricted binary divisor function.

## 15. Heath–Brown, Theorem 2

**Finding.** [Heath–Brown, *The divisor function $d_3(n)$ in arithmetic progressions*, pp. 31–33, Theorem 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf#page=3), [journal record](https://doi.org/10.4064/aa-47-1-29-56), supplies the required **sum over moduli of maxima**, with the shift free to vary inside the maximum. [`HB`](../src/Laws89.lean) only requires the restriction to unit classes and integer endpoints.

1. Identify [`free 3`](../src/Tail89.lean) with the number of ordered factorizations of a positive integer into three positive integers. No roughness requirement, primality restriction or mask belongs inside this citation.
2. In the residue main term the dependence on the residue is through its gcd with $q$. Use the unit-class value for $M(q,u)$ independently of the future choice of $N,P$. Define $M(q,0)=0$. The endpoint zero is never passed to the asymptotic theorem.
3. For $2\le q\le P$ let $E(q)$ be the maximum over $1\le u\le N$ and unit residues of the absolute error in [`raw`](../src/HB86.lean). This finite maximum is dominated by the published maximum. Drop the nonnegative $q=1$ term and set $E=0$ outside the range. If $P=1$ the sum is empty.
4. For $2\le N$, $1\le P\le N$, fix $\epsilon=1/1000$ and enlarge the constant for bounded initial values. The resulting sum is at most $C N^{40/51+1/1000} P^{7/17}$. At $P=N^{1/2}(\log N)^B$ the power of $N$ is $1-1/102+1/1000$. This is a scale check. It gives no pointwise saving for every individual modulus.

The convolution weights, endpoint changes and discarded terms are separate obligations of the project. See [`Sieve89`](../src/Sieve89.lean), [`Tail89`](../src/Tail89.lean) and [`Laws89`](../src/Laws89.lean). The maximum permits the same fixed $X$ throughout the application. No averaging over $X$ is introduced.

## Consistency checks and limits

A useful way to check the spectral bookkeeping is to retain the same row label $i$ in the tensor $A_{ix}\overline{A_{iy}}$. A common unit phase cancels on that row. The two-column product does not permit independent reweighting of the two occurrences. [`mixed` and `duplicated`](../src/Lines96.lean) also illustrate why equal total mass, for example weights $(2,0)$ and $(1,1)$, does not certify equal quadratic cost.

For a separate finite diagnostic, keep the common shift and let a unit residue act by translation on the group of unit labels. Give two observations relative time windows centered at $0$ and $3/20$, each of half-width at most $1/100$ and mass one. Use the diagonal overlap of labels as the local intersection kernel, with off-diagonal baseline $\beta$ and diagonal value $\alpha$. For a signed vector $v$ the pairing is $(\alpha-\beta)\sum |v_i|^2+\beta|\sum v_i|^2$. Projecting off constants removes only the second term for a mean-zero vector. This records what a translation-invariant comparison can measure. Neither the choice of time windows nor the label pairing supplies cancellation for actual arithmetic coefficients. No cohomological or zero-distribution assertion is used to discharge any hypothesis.
