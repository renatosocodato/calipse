# Supplementary Material for “Calibration in Peak-Normalized Spectral Exclusion”

## S1. Matching responses and five-reading separation

### S1.1 Analytic example and endpoint conventions

A positive stress step $\sigma_0$ is applied to a linear fractional Kelvin–Voigt specimen at rest. With elastic modulus $E>0$, fractional coefficient $K_{1/2}>0$, a Caputo half-derivative, and zero initial strain, the constitutive law is $K_{1/2} D_t^{1/2}\epsilon+E\epsilon=\sigma_0$ [@MainardiSpada2011]. Here $A=\sigma_0/E$ and $k=E/K_{1/2}$. In dimensionless time $\tau=k^2t$, the response $F=f/A$ starts at zero and satisfies $(1+\sqrt{\lambda})\mathcal L[F](\lambda)=1/\lambda$. The accompanying Lean 4 proof verifies this transfer identity for real $\lambda>1$ and the spectral representation
$$
F(\tau)=\frac{2}{\pi}\int_0^\infty \frac{1-e^{-\tau v^2}}{1+v^2}\,dv.
$$
The positive rate distribution is a probability law with infinite support. The null model counts an amplitude at $x=1$ in the calibrated plateau parameter as a limit of positive-rate plateaus. The long-time value of the exact limiting response omits that amplitude. A linear ramp belongs to the closure of normalized shapes and has no finite plateau.

### S1.2 Existence, uniqueness, and stability of the same-mean rival

Map rates to $x=e^{-u}$ in the time unit used for $t_j$. The key fact is a bound on how often a linear combination can vanish. A nonzero linear combination of $1,x^{t_1},\ldots,x^{t_{2n}}$ has at most $2n$ zeros on $(0,1]$ when stationary zeros count twice. In log coordinates, factor out one exponential and apply Rolle's theorem inductively. Each stationary zero contributes once to the derivative in addition to the zeros in the intervening gaps. Applying the same count to the factored derivative rules out a vanishing second derivative at a stationary zero when the count is saturated. A zero at $x=0$ removes the constant term. Infinite support puts the target moment vector in the interior of the convex hull of $(x^{t_j})_j$. A supporting function through the target would have to vanish on the support, which cannot lie in its finite zero set.

For the $2n+1$ functions $1,x^{t_1},\ldots,x^{t_{2n}}$, the following construction gives the upper principal representation [@KarlinStudden1966, Chap. II, Sec. 3; @Huybrechs2022]. Let $m$ denote the target vector of the $2n$ positive-power moments. Increase $\rho$ from zero until $(m-\rho\mathbf 1)/(1-\rho)$ reaches the boundary of the compact hull. Such a value lies strictly between zero and one because $m$ is interior and the ray from $\mathbf 1$ through $m$ leaves the hull. This constructs a new representation with mass $\rho$ at $1$. The supporting function at this boundary is nonnegative on the whole interval. Its target integral is strictly positive by interiority. Since the residual integral is zero, all of that positive target integral comes from the endpoint mass in this representation, so the function is positive at $1$. Its zeros allow at most $n$ residual nodes, counting an interior zero twice and dropping the constant term if the residual includes $0$.

To see why all $n$ nodes are interior, suppose there are at most $n-1$ interior nodes. Add distinct points in $(0,1)$ until there are $n-1$ distinct interior points, then choose a nonzero combination of just the $2n$ positive powers with double zeros there and a zero at $1$. These are $2n-1$ homogeneous linear conditions. The zero count is saturated, so the interior zeros are nondegenerate extrema and the combination keeps one sign. It also vanishes at $0$. It can therefore be oriented to have positive target integral while vanishing at every node of the finite representation, which contradicts the moment match. The endpoint $1$ contributes nothing to the step readings, so the interior nodes give a null of plateau $Ap_0=A(1-\rho)<A$.

To see why the match determines the plateau, write $T=t_{2n}$ and $\phi_j(x)=(1-x^{t_j})/(1-x^T)$. The quotients are continuous on $[0,1]$ with endpoint values $1$ at $0$ and $t_j/T$ at $1$. Two normalized representations with at most $n$ nodes each have a signed difference supported on at most $2n$ nodes. At positive times the difference has the form $J+Rt+\sum_i c_i(1-e^{-u_it})$, where $J$ and $R$ are the jump and ramp coefficients. Each nonzero endpoint coefficient uses one slot. With $m'$ interior rates and $R=0$, a nonzero difference has at most $m'$ roots. The $2n$ reading times give too many if $J\ne0$, and when $J=0$ the additional root at time zero gives the contradiction. If $R\ne0$, apply Rolle's theorem and the exponential zero count to its derivative, which has one constant term and one exponential for each interior rate. Counting the optional time-zero root again shows that all signed weights must vanish. The unique matching representation has $n$ visible interior nodes. No extra invisible endpoint can occupy a slot. The final absolute reading restores their amplitudes and plateau.

Now let the trace vary. Consider any sequence of compatible absolute null means approaching the target means. The last absolute reading and the normalized shape converge to their target values. Any accumulation point of the normalized node and weight parameters must give the target shape by continuity on the compact parameter domain. By uniqueness, every such point uses the same $n$ interior nodes and weights up to permutation. If a candidate node still approached $1$ along a subsequence, compactness would give a limiting representation with at most $n-1$ interior nodes, contrary to uniqueness. Thus the nodes stay away from $1$ once the readings are close enough. The last absolute reading restores the physical plateau, which is continuous at each of these accumulation points. Thus the compatible plateaus tend to $Ap_0$.

### S1.3 Five-reading test

For five uniform readings with $n=2$, a positive normalized null shape $z$ has $z_0=0$ and $z_5=1$ in the noiseless mean. The last coordinate is one because the noiseless means are nondecreasing. Its increments $d_i=z_{i+1}-z_i$ are moments of a nonnegative measure with at most two nodes. In fact $z_j$ is a convex mixture of $S_j(x)/S_5(x)$, with $S_j(x)=\sum_{\ell=0}^{j-1}x^\ell$. Each node contributes increments proportional to $x^i/S_5(x)$. The endpoint ramp and jump obey the same representation by continuity. The $3\times3$ Hankel matrix $(d_{i+j})_{i,j=0}^2$ is therefore singular.

For any positive mean $\mu$, the max perturbation is at most $\delta\|\mu\|_\infty$ and the noisy max is at least $(1-\delta)\|\mu\|_\infty$. Consequently $\|N(Y)-N(\mu)\|_\infty\le 2\delta/(1-\delta)$, including when the maximizing index changes. The measurable rule rejects when a positive-peak record has its first four normalized readings inside the target box of one normalization-error radius. Every admissible target record lies in that box. A null record admitted by this test would lie in both the target box and the box around its normalized null mean. The Hankel separation certificate excludes that overlap in the sup norm on the first four normalized coordinates. The fifth noisy ratio is unnecessary for the distance calculation, and the fifth reading is used when computing the peak.

The check can be made directly from the five analytic means. If an observed record were consistent with both models, the first four noiseless null ratios would satisfy
$$
\left|z_j-f_j/f_5\right|\le 4\delta/(1-\delta),\qquad 1\le j\le4.
$$
Fix $z_0=0$ and $z_5=1$. Form an enclosing box using rational lower and upper bounds on each $f_j/f_5$. At $\delta=0.00011875549$, the three leading principal minors of the increment Hankel matrix exceed $0.7451$, $0.03232$, and $6.57\times10^{-12}$, respectively, at all 16 corners of the enclosing box. Since the matrix is affine in the four free coordinates and the positive-definite cone is convex, the entire box excludes singular Hankel matrices. Smaller error bounds give nested boxes. The rule abstains when the observed peak is zero.

## S2. Calibration bounds and precision certificates

### S2.1 Attaining the calibration power bounds

The same-mean rival reproduces the entire distribution of $Y$. By calibration independence the likelihood comparison for the simple pair depends only on $C$. For either uniform law, the target interval starts and ends at or to the right of the corresponding null endpoints. The target-to-null density ratio on the overlap is $p$ under relative calibration and one under additive calibration. Any target-only observations lie above the null support. For additive Gaussian calibration the likelihood ratio is nondecreasing in $C$. In each case a right-tail test at the null $(1-\alpha)$ quantile therefore attains the largest power allowed by the pair. When the trace is exact, restricting rejection to $Y=f$ gives the same result over the composite null, since all nulls with that trace have plateau $Ap_0$.

For a noisy trace and $\bar p_\delta<1$, consider the fixed window $W_\delta(f)$ and the cutoff $Q_{1-\alpha}(A\bar p_\delta)$. The target enters the window almost surely. Every null that can enter has its mean in the enlarged box and hence plateau at most $A\bar p_\delta$. Its rejection probability is at most $\alpha$, and the target power is $B(\bar p_\delta,s)$. When the cap is at least one, independent randomization gives the stated baseline.

At the reference calibration the conservative fixed cutoff is $(0.81189362+0.225)A=1.03689362A$. It gives power $(1.25-1.03689362)/0.5=0.42621276$. Section S2.2 shows how an observable cutoff inherits this guarantee. Section S2.4 uses the probability of entering the window to justify a lower fixed cutoff and determine the optimum.

### S2.2 Computing a plateau cap on a uniform grid

For uniform times use $x=e^{-hu}$, set $f_0=0$, $d_i=(f_{i+1}-f_i)/A$, $v_i=d_i$, and $K_{ij}=d_{i+j}-d_{i+j+1}$ for $0\le i,j<n$. In the basis $1,(x-1),\ldots,x^{n-1}(x-1)$ the target Gram matrix has upper-left entry 1, off-diagonal block $-v$, and positive-definite lower block $K$. The upper principal representation preserves $v,K$ after removing its endpoint mass, since the nonconstant basis functions vanish at 1. The rival then has rank $n$ and upper-left entry $p_0$. The zero Schur complement gives $p_0=v^\top K^{-1}v$. Minimizing the corresponding target quadratic form with the coefficient of 1 fixed gives the variational formula in Section 3.

To compute $S(Y)$ in measurement units, use a candidate mean vector $w$ in the observed compatibility box. Set $w_0=0$ and form $v,K$ as above with unscaled differences $d_i=w_{i+1}-w_i$. At any compatible null with positive-definite $K$, the Schur value $v^\top K^{-1}v$ equals its plateau. Positive definiteness requires $n$ distinct visible modes, which occupy all $n$ available slots. If $K$ is positive definite at every box vertex, it is positive definite throughout the box. On that domain $v^\top K^{-1}v=\sup_b(2v^\top b-b^\top Kb)$ is convex in the readings, so the largest vertex Schur value is a valid $S(Y)$. This calculation needs only the observed box. Applied to the expanded target box and divided by $A$, it supplies the cap in Section 3. If the vertex check fails, the observed-box rule abstains.

For any observed target trace, each endpoint of its compatibility box falls inside the corresponding enlarged target interval. If the enlarged target box passes the vertex check, every point in it has a positive-definite $K$ and Schur value at most $A\bar p_\delta$. In particular, all observed-box vertices pass and $S(Y)\le A\bar p_\delta$. Thus the observed-box rule contains the target event $C>Q_{1-\alpha}(A\bar p_\delta)$ up to probability zero, where $Q_{1-\alpha}$ is the calibration quantile function. Its rejection event is Borel. There are finitely many vertex matrices with entries continuous in $Y$. Positive definiteness defines an open condition in the space of symmetric matrices. On that domain the vertex Schur values and their finite maximum are continuous. By Section 2.2 the rule controls false exclusion over the full null. The analyst specifies the relative reading-error bound and the instrument calibration law. For the additive uniform law with a known half-width $b$, the cutoff is $S(Y)+(1-2\alpha)b$. The reference design has $b=0.25A$. Only the power calculation uses the target parameters $A$ and $k$.

### S2.3 Crossings and precision in the analytic example

At $\alpha=0.05$, write $z=\Phi^{-1}(0.95)$ and $u=\omega/s$. Below saturation of the additive uniform power, the derivative of Gaussian power minus uniform power is $\phi(u-z)-1/(2\sqrt3)$. It has at most two zeros, since the normal density rises to its mode and then falls. The two powers agree at $u=0$. The rational CDF certificate places their difference below zero at $u=0.1$, above zero at $u=2$, and below zero at uniform saturation $u=2\sqrt3(1-\alpha)$. Beyond saturation the uniform power remains one and the Gaussian power stays below one. These signs prove exactly two crossings at positive $u$.

For the precision specifications, each power envelope is nonincreasing in $s$ at a fixed plateau fraction. A lower envelope reaching 0.8 certifies sufficiency. An upper envelope falling below 0.8 rules out all larger $s$ in the law's domain. The Figure 3 endpoints are rounded outward to two decimals in percent of the target plateau. For trace sensitivity, smaller relative errors give nested compatibility boxes and retain the bounds certified at larger widths. At trace-error half-width 0.1377078247% the cap is below $A$. At 0.1377229310% one corner has a Schur value above $A$. The lower power bound at the first width is $0.050004$. These two widths bracket the point where this calculation ceases to guarantee a strict gain.

### S2.4 Attaining the four-reading upper bound under uniform reading errors

Take $\alpha=0.05$, $\delta=10^{-4}$, $r=r_\delta$ and $D=\bar p_\delta-p_0$. With independent additive uniform calibration of half-width $0.25A$, reject inside $W_\delta(f)$ when $C/A>p_0+0.225$. A null mean outside the enlarged box cannot enter the window. For a mean $q\ne f$ in the box, extend the ray from $f$ through $q$ to the boundary point $w$ and write $q=(1-\theta)f+\theta w$ with $0<\theta\le1$. The vertex check in Section S2.2 holds on this box. The Schur value divided by $A$ is convex, equals $p_0$ at $f$ and is at most $\bar p_\delta$ at $w$. Thus $P/A\le p_0+\theta D$.

Choose a coordinate $j$ where $w$ meets a face of the box. Write $c_\pm=1\pm\delta$ and $I(m)=[c_-m,c_+m]$. The overlap length on either face is
$$
|I(q_j)\cap I(f_j)|=
\begin{cases}
c_+f_j-c_-q_j,&w_j=rf_j,\\
c_+q_j-c_-f_j,&w_j=f_j/r
\end{cases}
=2\delta f_j(1-\theta).
$$
The null reading is uniform on an interval of length $2\delta q_j$. Entry in the whole window requires entry in coordinate $j$, so
$$
\Pr_q\{Y\in W_\delta(f)\}\le (1-\theta)f_j/q_j
\le \frac{1-\theta}{1-(1-1/r)\theta}.
$$
The last inequality uses $q_j/f_j\ge1-(1-1/r)\theta$. This calculation needs only the marginal law of that coordinate. For $q=f$ the window probability is one and we take $\theta=0$.

The null calibration tail equals $\max\{0,\min\{1,\alpha+2(P/A-p_0)\}\}$ and is at most $\alpha+2D\theta$. Independence of calibration and the trace gives the product of the window probability and that tail. The inequality
$$
\frac{1-\theta}{1-(1-1/r)\theta}(\alpha+2D\theta)\le\alpha
$$
holds throughout $[0,1]$ if $2D\le\alpha/r$. After substituting $2D\theta\le(\alpha/r)\theta$, subtracting $\alpha$ times the denominator from the numerator leaves the nonpositive remainder $-(\alpha/r)\theta^2$. At the reference design, $2D\le0.008652$ and $\alpha/r>0.04998$. Thus the rejection probability is at most $\alpha$ throughout the composite null. The target and same-mean rival both enter the window with probability one. The test rejects the rival with probability $\alpha$ and has target power $0.05+2(1-p_0)$, which rounds to 43.49%. This stronger statement is for the prespecified target and uses the uniform reading-error marginals. The observed-box rule and the lower envelopes in the figures retain the support-based guarantee.

## S3. Formal and numerical verification

Lean checks existence, uniqueness and plateau stability for arbitrary reading times. Lean also checks ratio-record equivalence, the matched-pair upper bounds and the variational formula for the plateau gap on an equally spaced grid. The observable rule in Section S2.2 combines the verified Schur bound and the event-inclusion lemmas with the Borel argument given there.

For the uniform model, Lean checks the scalar product bound in Section S2.4, the condition $2D\le\alpha/r$ given the plateau enclosures and the rounding of the power to 43.49%. The proof in Section S2.4 combines convexity, interval overlap, the calibration tail and independence to establish attainment over the composite null.

Lean connects the rational reading enclosures to the analytic response. The five-reading checks cover normalized separation, power and uniform null risk. The anonymous Python verifier recomputes the Figure 1 power and Hankel checks from the supplied enclosures.

Lean checks the highlighted Figure 2 power ranges, the two positive crossings, the Figure 3 trace-width bounds and the 18 calibration specifications. The midpoint curves and the shading between plotted grid points are numerical displays.

All 90 audited statements passed Lean 4 kernel replay. Their transitive axiom dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The checked proofs contain no incomplete proof placeholders. All guarantees are conditional on the measurement assumptions stated in Section 2.

## References
