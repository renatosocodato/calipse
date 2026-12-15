# CALIPSE — Additive plateau calibration

At the FCAA threshold of $2n$ readings, let $A$ be the true target plateau and let $P_0=A(1-\omega)$ be the unique lower plateau of the $n$-mode rival that reproduces the target's absolute mean readings. With an independent additive uniform calibration error of half-width $b$, the gain with exact trace readings is $\min(1-\alpha,(A-P_0)/(2b))$ at the same composite-null risk ceiling $\alpha$. For the reference half-order step, the gain under ±25% additive plateau error and ±0.01% relative trace error is certified at 37.62–38.49 percentage points. The corresponding calibration law with relative error gave 46.08–47.15 points. Here the two uniform laws have the same half-width at the target plateau. The source of all means and plateau bounds is the [FCAA family derivation](05_CALIPSE_FCAA_FAMILY.md).

## Calibration as a location experiment

Take $Y_j=\mu_j(1+\delta U_j)$ with independent uniform $U_j$ on $[-1,1]$, as in the trace experiment. Independently record $C=P+bV$. The absolute error scale $b>0$ is fixed across all target and null plateaus and $V$ has a known continuous distribution $F$. The analysis uses the signed calibration reading, including negative values. Write $\eta=b/A$ and $z_\alpha=F^{-1}(1-\alpha)$, with the quantile taken where its upper-tail probability is $\alpha$. All ratios use the observed trace peak.

The same-plateau proportional null induces exactly the target law of $(N(Y),C)$, so the optimal power at the shared risk ceiling is $\alpha$ for this record. The other FCAA null, with plateau $P_0$, gives the target's entire law of $Y$. It supplies an upper bound on power for the full record $(Y,C)$ by comparing the calibration laws alone. For the additive uniform and Gaussian laws, a right-tail test is most powerful for this simple pair. For the uniform law the density ratio is one on the overlap and increases to infinity on the upper part of the target support. For the Gaussian law the log density ratio increases linearly in $C$. More generally the same argument applies when the additive location family has a nondecreasing likelihood ratio for the positive shift. The cutoff is $P_0+bz_\alpha$, giving the upper power bound
$$
B_F(P_0/A)=1-F\!\left(z_\alpha-\frac{1-P_0/A}{\eta}\right).
$$

For the composite null, let $S_\delta(Y)$ be the supremum plateau over admissible null means consistent with the observed trace bounds, as in the family derivation. Exclude if the compatibility set is empty. Otherwise exclude when $C>S_\delta(Y)+bz_\alpha$, with abstention when the supremum is infinite. Under any null with true plateau $P$, the compatibility set contains $P$ almost surely. Conditional on $Y$, exclusion requires $V>z_\alpha$ and has probability at most $\alpha$. This controls the supremum risk over all mode weights, rates and valid finite-plateau limits, without a null grid.

With exact traces the set on the target trace has unique plateau $P_0$. The composite-null rule then attains the upper bound. With bounded trace error, any certified cap $A\bar p_\delta$ on the null plateau over the enlarged target box also bounds $S_\delta(Y)$ on nonempty compatibility sets under the target. An empty set already leads to rejection. The resulting bounds on the optimal gain are
$$
\big[B_F(\bar p_\delta)-\alpha\big]_+
\ \le\ \Delta_\alpha^{\rm add}\ \le\ B_F(p_0)-\alpha,
\qquad p_0=P_0/A.
$$
The positive part uses the attainable level-$\alpha$ randomized baseline when the deterministic bound is weaker. A cap at or above $A$ can make this lower bound uninformative. The exact trace reconstruction and local stability from the FCAA ensure a strictly positive certified gap for each fixed target at sufficiently small trace error. Equivalently, if a proposed rule has supremum risk $s<\alpha$ over the positive-peak nulls, independent extra rejection with probability $(\alpha-s)/(1-s)$ among non-exclusions on such valid records can saturate the ceiling without lowering power. All limits and bounds are conditional on the stated noise law and fixed target.

## Uniform calibration: how much gain survives

For $V$ uniform on $[-1,1]$, $z_\alpha=1-2\alpha$. The exact-trace gain and the finite-trace certificate reduce to
$$
\min\!\left\{1-\alpha,\frac{[1-\bar p_\delta]_+}{2\eta}\right\}
\ \le\ \Delta_\alpha^{\rm add}\ \le\
\min\!\left\{1-\alpha,\frac{\omega}{2\eta}\right\}.
$$
With $\delta=0$, take $\bar p_0=p_0$ and the two sides agree. With $b=0$, full power follows for exact trace readings or whenever the noisy-trace plateau cap is below $A$. For $b>0$, full power with exact traces holds precisely when $\eta\le\omega/[2(1-\alpha)]$. With noisy traces the same threshold with $1-\bar p_\delta$ is sufficient, and the threshold with $\omega$ is necessary. For each fixed FCAA target the bracket contracts as $\delta\to0$. At fixed $b/A>0$, both the uniform-additive and relative versions permit arbitrarily small gain over the family, because the FCAA plateau gap can approach zero. With fixed absolute $b$ and fixed dimensionless trace shape, changing $A$ changes the effective calibration precision $b/A$.

To compare with the relative uniform law, take that law's error half-width to be $\eta P$ and the additive law's to be $\eta A$. At the target they match. At the exact same-mean null of plateau $P_0<A$, the additive interval is wider. With exact trace readings and before either envelope saturates, the retained fraction of the relative-calibration gain is exactly
$$
\frac{\Delta_\alpha^{\rm add}}{\Delta_\alpha^{\rm rel}}
=\frac{1}{1+(1-2\alpha)\eta}.
$$
At $\alpha=0.05,\ \eta=0.25$, this is 81.63%. The two exact curves saturate at the same gain ceiling $1-\alpha$, potentially at different half-widths. The ordering is a property of the specified matched laws and level, not a general comparison of calibration devices. With nonzero trace noise, the independent certificates can establish a strict difference where their intervals are disjoint.

### Half-order cases from the FCAA

The table uses the same $n=2$ design, $\kappa=k\sqrt h$, $\alpha=0.05$, relative trace half-width $\delta=10^{-4}$ and calibration half-width $\eta=0.25$ at the target. Gains are above the best ratio-only-record power with calibration and are reported in percentage points, rounded outward.

| $\kappa$ | Uniform additive calibration | Uniform relative calibration |
|---:|---:|---:|
| 0.5 | 64.42–65.46 | 78.92–80.19 |
| 1 | 37.62–38.49 | 46.08–47.15 |
| 2 | 20.05–20.81 | 24.56–25.49 |

At $\kappa=1$, the certified additive threshold for guaranteed full power is at least 9.9003% of $A$; the exact-trace threshold is approximately 10.1280%. With the same trace error the relative calibration certificate guaranteed full power through 10.8687%. The [numerical certificate](additive_calibration_certificate.json) propagates the prior outward rational intervals using only exact fractions. It also reports half-widths of 0.10 and 0.50 and brackets the full-power thresholds for each scale.

## Gaussian calibration as a second additive law

For standard Gaussian $V$, $b$ is a standard deviation and $F=\Phi$. With exact traces,
$$
\Delta_\alpha^{\rm Gauss}
=\Phi\!\left(\frac{\omega}{\eta}-\Phi^{-1}(1-\alpha)\right)-\alpha.
$$
With noisy traces, substituting $1-\bar p_\delta$ for $\omega$ and clipping below at zero gives the stated lower bound. At each fixed positive finite gap and positive finite standard deviation, the exact gain is strictly positive and full power is approached continuously as $b\to0$. The finite full-power region for uniform calibration comes from its bounded support. For equal calibration variances between the Gaussian and uniform models, the Gaussian standard deviation is the uniform half-width divided by $\sqrt3$. The Gaussian formula is a robustness result for the additive location argument. The table compares only uniform laws with matched target half-widths.

The gap in plateau remains the relevant physical contrast. Under additive error the exact-trace uniform power gain depends on its size in units of instrument error, $(A-P_0)/b$. The normal case replaces linear saturation by the normal tail. The analysis concerns the specified calibration laws and relative trace noise. Extending it to additive trace noise would change the distribution of ratios and require a new indistinguishability argument.

## Independent mathematical consultations

GPT-6.2 Astra and Claude Fable 5.2 confirmed the proportional control, the attainment for exact traces and the conditioning argument over the composite null. Fable emphasized the use of the exact relative-noise compatibility interval in the Schur certificate. Both distinguished standard deviation from half-width for the Gaussian comparison. The table therefore keeps uniform laws and matches their half-widths at the target. Capsule · Astra · Fable

The manuscript compares all three calibration laws at matched target SD in [Figure 1](05_CALIPSE_FCAA_FAMILY.md#power-curves-at-matched-calibration-precision).
