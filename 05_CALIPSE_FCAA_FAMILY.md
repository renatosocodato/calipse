# Calibration in Peak-Normalized Spectral Exclusion

*What the Peak Conceals: Calibration and the Limits of Relaxation-Mode Testing*

**CALIPSE** stands for **Cali**bration in **P**eak-Normalized **S**pectral **E**xclusion.

At the $2n$-reading ambiguity threshold, a finite-mode rival reproduces the unnormalized response with a lower plateau than the target. For every fixed FCAA target and design, the fraction of plateau missing from that rival controls how much calibrated absolute readings gain over peak ratios. The gain is strictly positive at every fixed target with sufficiently small trace error, yet it can be arbitrarily small across the family for any fixed positive calibration error. With exact trace readings the power curve is explicit. With bounded trace error, the same curve yields certified two-sided bounds. The scientific inputs are the [FCAA parent](https://github.com/renatosocodato/moment-margin/releases/tag/v1.0.0) and its certificates.

## Observation and risk

Let $f_j=A\int(1-e^{-st_j})\,d\sigma(s)$, where $\sigma$ is a probability law of infinite support on positive rates, $A>0$, and $0<t_1<\cdots<t_{2n}$. The comparison class contains at most $n$ positive exponential modes with free plateau $P$, including nonnegative boundary weights and rate limits at zero and infinity for finite $P$. The independently measured plateau is $C=P(1+\eta V)$, with $P=A$ for the target. The trace is $Y_j=\mu_j(1+\delta U_j)$, with independent uniform $V,U_j$ on $[-1,1]$ and $0\le \delta,\eta<1$. The baseline is known. Compare the records $(N(Y),C)$ and $(N(Y),\max_jY_j,C)$, where $N(Y)=Y/\max_jY_j$ on positive peaks. The second record is equivalent to $(Y,C)$. The risk ceiling $\alpha\in(0,1)$ is the same supremum false-exclusion probability over the entire null for both records. Zero peaks may be handled by abstention.

The upper principal representation in the FCAA construction puts mass $1-p_0$ at the invisible node $x=1$ after division by $A$, and has $n$ interior nodes carrying total mass $p_0\in(0,1)$. The $n$ visible nodes reproduce the $2n$ absolute means with plateau $P_0=Ap_0$. Write $\omega=1-p_0$. Scaling the visible weights by $1/p_0$ produces a rival of plateau $A$ with a proportional trace. Under relative noise this rival has exactly the target distribution of $(N(Y),C)$. The best ratio-based level-$\alpha$ rule therefore has power $\alpha$, which is attained by randomization on admissible records. The uncalibrated record $Y$ alone also has power at most $\alpha$, because the unscaled rival gives exactly the target distribution of $Y$.

## Exact gain and finite-noise bounds

For $\eta>0$ define
$$
c_\eta=\frac{1+\eta}{2\eta}-\alpha,\qquad
g_\eta(w)=\min\{1-\alpha,\ c_\eta[w]_+\}.
$$
For exact trace readings ($\delta=0$), the optimal gain in power from retaining the divisor is
$$
\boxed{\ \Delta_{\alpha}(f,t;\eta,0)=g_\eta(\omega)\ }.
$$
For $\eta=0$ and exact trace readings the gain is $1-\alpha$. To see why the formula is sharp, compare the target with the same-mean null of plateau $Ap_0$. Conditional on either hypothesis the trace law is identical. In units of $A$ the calibration laws are uniform on $I_1=[1-\eta,1+\eta]$ and $I_{p_0}=p_0[1-\eta,1+\eta]$. On the overlap the target to null density ratio is $p_0$. All target mass above the null support can be rejected without spending risk. The level-$\alpha$ test for this simple pair yields an upper power bound $\alpha+g_\eta(\omega)$ for the composite-null problem, including when $\delta>0$ because both traces still have the same noise law.

For the lower bound, a rule that does not require the target readings in its input uses the null-compatibility set
$$
\mathcal P_\delta(y)=\{P:\ P\text{ is the plateau of an admissible null mean }q
\text{ with }q_j(1-\delta)\le y_j\le q_j(1+\delta)\text{ for all }j\}.
$$
Exclude if the set is empty. Otherwise exclude when $C>\sup\mathcal P_\delta(Y)[1+(1-2\alpha)\eta]$, with abstention when the cap is infinite. On any null, $\mathcal P_\delta(Y)$ contains its true $P$ almost surely. For $\eta>0$, conditionally on the trace, rejection thus requires $V>1-2\alpha$. The conditional false-exclusion probability is at most $\alpha$. For $\eta=0$, rejection on valid null records has probability zero. The same proof allows replacement of the supremum by any certified upper cap on nonempty sets. The compatibility event is measurable: bounding the finite plateau in successive compact intervals yields a countable union of closed feasibility projections. The same argument applies to the event that the supremum exceeds a rational threshold.

At $\delta=0$, all nulls matching the target trace have the same plateau $Ap_0$, as shown below. The calibration cutoff on this trace is consequently the most powerful cutoff for the simple pair. This proves equality for the composite null. For $\delta>0$, let $r_\delta=(1+\delta)/(1-\delta)$, and let $\bar p_\delta$ be any upper bound on $P/A$ for null means lying in the enlarged box $\prod_j[f_j/r_\delta,r_\delta f_j]$. Every null compatible with a target realization is within this box. The compatibility rule therefore yields the following bounds on the optimal gain at the shared risk ceiling:
$$
g_\eta(1-\bar p_\delta)\ \le\ \Delta_\alpha(f,t;\eta,\delta)\
\le\ g_\eta(\omega).
$$
The lower bound uses the level-$\alpha$ randomized rule when the deterministic guarantee is below $\alpha$. With exact calibration, a finite cap $\bar p_\delta<1$ suffices for full power. The results are finite-sample and analytic. Their uncertainty bounds are not confidence intervals estimated from data.

## Why the same-mean rival plateau is unique

Write $x=e^{-s}$, $T=t_{2n}$ and $\phi_j(x)=(1-x^{t_j})/(1-x^T)$. The FCAA zero-count argument gives the Chebyshev property of $(\phi_j)_{j=1}^{2n}$ on $[0,1]$, including its continuous ramp and jump endpoint limits. A normalized null mean is a probability measure on at most $n$ nodes in this basis. If two such measures agree on all $2n$ functions, their difference is supported on at most $2n$ distinct nodes. The evaluation matrix has full column rank, by extending the node set to $2n$ distinct nodes if needed. The measures therefore coincide. The target's exact match from the parent already has $n$ positive interior nodes. All $n$ slots of a matching null are taken by those visible nodes. The absolute last reading recovers the weights from the normalized weights by division by $1-x_i^T$, which fixes its plateau. An additional invisible node or a ramp limit cannot be inserted into a matching $n$-mode representation.

This argument also gives local stability at every fixed FCAA target on an arbitrary ordered grid. For null means approaching the target, take convergent subsequences of the normalized weights and nodes on the compact simplex and node domain. After rescaling the last reading, continuity and uniqueness identify the limit with the same $n$ visible interior nodes. Thus all slots approach positive mass away from the invisible endpoint, and the recovered plateaus approach $Ap_0$. In particular the supremum of compatible plateaus in shrinking boxes converges to $Ap_0$. At each fixed target this yields a finite cap below $A$ for sufficiently small $\delta$ and convergence of the two gain bounds. This pointwise statement does not give a common tolerance across targets.

## The family quantity on arbitrary and uniform grids

For arbitrary times, $\omega$ also has the variational representation
$$
\omega
= \min\left\{\int p(x)\,d\sigma_x(x):
p\in\operatorname{span}(1,x^{t_1},\ldots,x^{t_{2n}}),\
p\ge0\text{ on }[0,1],\ p(1)=1\right\},
$$
where $\sigma_x$ is the pushforward of $\sigma$ by $x=e^{-s}$. The principal representation matches the integral of each such function. Since the contribution from its interior nodes is nonnegative, the integral is at least the endpoint mass. Equality follows by imposing double zeros at the $n$ interior nodes. The same $2n$-zero argument used in the FCAA calibrated exclusion proof gives a nonzero generalized polynomial, whose zeros exhaust the bound on $(0,1]$. It has constant sign away from these zeros, can be normalized at $1$, and is nonnegative on the closed interval. This identifies the missing plateau fraction without choosing a noise level.

On the uniform grid $t_j=jh$, work in units of $A$, use $x=e^{-hs}$, and write $d_i=(f_{i+1}-f_i)/A$ with $f_0=0$ and $i=0,\dots,2n-1$. Define
$$
v_i=d_i,\qquad K_{ij}=d_{i+j}-d_{i+j+1},\qquad 0\le i,j<n.
$$
The Gram matrix in the basis $1,(x-1),x(x-1),\ldots,x^{n-1}(x-1)$ has upper-left entry 1, off-diagonal block $-v$, and positive-definite lower block $K$. The latter is a Gram matrix for the positive measure $(1-x)^2d\sigma_h(x)$ of infinite support. In the lower-plateau $n$-atom rival, the same $v,K$ are preserved and the upper-left entry is $p_0$. The rank is $n$, hence $p_0=v^\top K^{-1}v$. Equivalently,
$$
\omega=\min_{\deg r\le n,\ r(1)=1}\ \int r(x)^2\,d\sigma_h(x).
$$
This follows by minimizing the target quadratic form over the coefficients of $r=1+(x-1)\sum_{j=0}^{n-1}b_jx^j$. The rank argument also applies to every admissible null mean whose corresponding $K$ is positive definite, including an endpoint jump at $x=0$. The plateau functional is convex in the mean vector wherever $K\succ0$, because $v^\top K^{-1}v=\sup_b (2v^\top b-b^\top Kb)$ and both blocks are affine. Positive definiteness at all vertices of the enlarged reading box certifies it throughout, and the largest vertex value supplies $\bar p_\delta$. For every fixed uniform-grid target, the Schur map is smooth near its positive-definite block. The vertex cap therefore differs from $p_0$ by $O(\delta)$. At fixed $\eta>0$ the two gain bounds are separated by at most $c_\eta(\bar p_\delta-p_0)$, which is also $O(\delta)$ for this target.

These representations give several boundaries. At fixed $\eta>0$, the exact-trace gain increases linearly with $\omega$ up to saturation at $1-\alpha$. For fixed $\omega$ it decreases with the calibration half-width whenever the curve is below saturation. At fixed $h$, comparing each $n$ with its own $2n$-reading threshold, the variational gap cannot increase with $n$. Approaching a spectrum supported on at most $n$ interior nodes can make $\omega$ arbitrarily small, by a trial polynomial that vanishes at those nodes and is one at $x=1$. The target can remain infinitely supported by retaining a vanishing positive admixture of the original spectrum. For any grid, also
$$
0<\omega\le1-f(t_{2n})/A
$$
because the exact rival must have plateau at least as large as its last reading. Thus for any fixed $\eta>0$, delaying the final reading towards the true plateau can make the optimal gain arbitrarily small, even with no trace noise. These two limits rule out a positive uniform guarantee under the FCAA assumptions.

## Finite half-order comparison

Use $n=2$ and $f_j/A=1-\exp(\kappa^2j)\operatorname{erfc}(\kappa\sqrt j)$, where $\kappa=k\sqrt h$. Three fixed values, $\kappa=0.5,1,2$, suffice to show how the theoretical difference between plateaus propagates to the power gain without requiring an optimization over times. The independent measurement errors and the four-reading protocol are identical across cases. At $\alpha=0.05$, $\delta=10^{-4}$ and $\eta=0.25$, the certified gain is:

| $\kappa$ | Invisible mass $\omega$ (approx.) | Gain in percentage points, outward rounded |
|---:|---:|---:|
| 0.5 | 0.32728 | 78.92–80.19 |
| 1 | 0.19243 | 46.08–47.15 |
| 2 | 0.10402 | 24.56–25.49 |

The table presents three certified cases, without assuming monotonicity between them. The $\kappa=1$ result reproduces the previous fixed-target certificate at the displayed precision. With later dimensionless sampling in these cases, the rival plateau approaches the target plateau and the calibration carries less discriminating information. The [rational certificate](family_certificate.json) also gives the gain at calibration half-widths 0.10 and 0.50 and the guaranteed full-power limit. It is generated by [certify_family.py](certify_family.py), using the unmodified FCAA interval routines at the pinned parent commit and the existing four-reading vertex certificate. There are exactly three cases and 16 vertices per box. No sampling or parameter tuning is used.

## Additive error in the plateau measurement

A calibration law with fixed absolute half-width $b$ gives exact gain $\min\{1-\alpha,(A-P_0)/(2b)\}$ for noiseless trace readings. The same ratio record has power $\alpha$. For a noisy trace, substituting the certified upper null plateau $A\bar p_\delta$ for $P_0$ gives the lower power bound, with zero gain as the baseline. At the reference scale ($\kappa=1$), matching the additive and relative half-widths to 25% at the target gives 37.62–38.49 percentage points of gain under additive calibration and 46.08–47.15 under relative calibration. The [additive-calibration derivation](06_ADDITIVE_CALIBRATION.md) gives the composite-null test, compares all three scales, and extends the result to Gaussian calibration with standard deviation $b$. Both derivations use the same relative error law for the trace.

## Independent mathematical consultations

GPT-6.2 Astra and Claude Fable 5.2 confirmed the arbitrary-grid uniqueness argument, the uniform-grid Schur complement and endpoint-mass identity, and the loss of a uniform positive gain. Fable noted that the vertex computation relaxes the physical null, so its value is an upper cap on the rival plateau. Both suggested extending the family check beyond a single scale. The three fixed scales separate the certified gain intervals and retain the original scale as an exact replay target. Broader numerical sweeps are unnecessary for this comparison. Capsule · Astra · Fable
