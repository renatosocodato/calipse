# What Is Lost at the Peak?

## Four readings under uncertain plateau calibration

For the half-order relaxation step of the FCAA parent, four peak ratios give optimal power 0.05 for excluding at most two positive modes at a maximum false-exclusion probability of 0.05. This remains true when the ratios are accompanied by an independent noisy plateau measurement. Retaining both the peak and the calibration gives power one when trace error is bounded by 0.01% of each mean reading and calibration error is bounded by 10.8687% of the true plateau. At 25% calibration error the certified gain is 46.086–47.146 percentage points. At 50% it is 27.275–27.903 points. These are bounds under an explicit analytic error law on one fixed target and design.

## Experiment and risks

Let the maintained-step response be read at times 1, 2, 3 and 4. In units of the target plateau, the target mean vector is $f_j=1-e^j\operatorname{erfc}(\sqrt j)$, with true plateau 1 and zero baseline. Null mean vectors have $q_j=\sum_{i=1}^{2} a_i(1-x_i^j)$ with $a_i\ge0$, $0\le x_i\le1$ and plateau $P=\sum_i a_i>0$. This allows collapsed modes, zero weights, jumps, and endpoint modes that contribute to the plateau while remaining invisible at finite positive times. The five-reading normalized result is taken from the FCAA parent.

The observed trace is $Y_j=\mu_j(1+\delta U_j)$. The independent plateau measurement is $C=P(1+\eta V)$, where the $U_j$ and $V$ are independent uniform variables on $[-1,1]$, $0\le\delta<1$ and $0\le\eta<1$. These errors are half-widths of the uniform distributions. Use the actual observed divisor $D=\max_j Y_j$, recomputed for the four-reading window. A zero trace has no admissible ratio and may be treated as an abstention. The target and the proportional rivals have positive divisors. Retaining $D$ with the ratios recovers the trace exactly.

The null risk of a rule is its supremum probability of declaring incompatibility over all the null means and their plateaus. The false-exclusion budget is $\alpha=0.05$, and power is the probability of exclusion for the target. Abstention counts as non-exclusion. The level-$\alpha$ power envelope compares the optimal rules under the same risk ceiling. For a null with any visible mass the record is valid with probability one. If the supremum risk over such nulls is $s<\alpha$, an independent additional exclusion with probability $(\alpha-s)/(1-s)$ on valid non-exclusions saturates the ceiling while retaining abstention on zero traces. The bounds below require only the shared risk ceiling. This randomization can only increase the stated lower bound.

## Bounds

The FCAA four-reading construction gives a two-mode null with mean $q=f$ and plateau $p_0<1$. Scaling its weights by $1/p_0$ gives a second null with plateau 1 and exactly proportional mean vector. The latter, under the same relative noise, has the same joint distribution of $N(Y)=Y/D$ and $C$ as the target. Thus ratios with or without $C$ have power at most $\alpha$. A constant randomized decision attains $\alpha$ on admissible records. Conversely, $Y$ without $C$ also has power at most $\alpha$, by the null with $q=f$. These controls distinguish the separate roles of absolute scale and plateau information.

For the full record $(Y,C)$, define
$$
 G_\eta(p)=\min\!\left\{1,\frac{1+\eta-p[1+(1-2\alpha)\eta]}{2\eta}\right\},\qquad \eta>0,
$$
and $G_0(p)=1$ for $p<1$. The null with mean $f$ has exactly the same $Y$ distribution as the target. Its calibration distribution is uniform on $p_0[1-\eta,1+\eta]$ and the target's is uniform on $[1-\eta,1+\eta]$. For $\eta>0$ the likelihood ratio on the overlap is $p_0$. The most powerful test against this simple null alone rejects above its upper endpoint and uses up to $\alpha$ of null probability on the overlap. This gives the upper bound $G_\eta(p_0)$ for the composite-null power envelope.

For a lower bound, take the target observation box $B_\delta=\prod_j f_j[1-\delta,1+\delta]$. A null mean can reach that box only if it lies in
$$
 Q_\delta=\prod_j \left[f_j\frac{1-\delta}{1+\delta},\ f_j\frac{1+\delta}{1-\delta}\right].
$$
The enlargement accounts for trace error in both models. Write $d_0=q_1$ and $d_k=q_{k+1}-q_k$ for $k=1,2,3$. The null moment matrix in the basis $1,x-1,x(x-1)$ is
$$
 \begin{pmatrix} P & -v^\top \\ -v & K\end{pmatrix},\qquad
 v=(d_0,d_1)^\top,\qquad
 K=\begin{pmatrix}d_0-d_1&d_1-d_2\\d_1-d_2&d_2-d_3\end{pmatrix}.
$$
It is the weighted Gram matrix of at most two atoms, so its rank is at most two. If $K$ is positive definite, the Schur complement vanishes and $P=p(q)=v^\top K^{-1}v$. In particular, a null containing an atom at $x=1$ and at most one visible distinct atom cannot enter $B_\delta$ once positivity is certified. The same argument excludes collapsed or vanishing modes in this box. The jump endpoint $x=0$ is included in the rank argument.

The verified upper cap $p_+\ge\sup_{q\in Q_\delta}p(q)$ covers all nulls that can reach $B_\delta$, regardless of $P$ elsewhere. Reject only for $Y\in B_\delta$ and $C>p_+[1+(1-2\alpha)\eta]$. On any null that can enter the box this forces $V>1-2\alpha$ for $\eta>0$. The other nulls do not enter the rejection region. At $\eta=0$ this rule has risk zero since $C=P\le p_+$ whenever $Y\in B_\delta$. Under the target the box always contains $Y$, giving power $G_\eta(p_+)$. Hence
$$
 G_\eta(p_+)-\alpha \ \le\ \text{optimal gain from retaining the divisor with calibration}\ \le\ G_\eta(p_0)-\alpha.
$$
At $\delta=0$, the two expressions coincide by taking $p_+=p_0$, giving the exact level-$\alpha$ power envelope. The lower-bound rule is constructed for the fixed analytic target, with composite-null validity. It is not a fitted classifier or an empirical power estimate.

## Rational certificate

The [reproduction script](certify_calibration.py) uses the [FCAA rational enclosures](fcaa_four_moment_intervals.json). It verifies positive definiteness of $K$ at all 16 vertices of the rational outer box. Because $K$ is affine and the positive-definite cone is convex, this certifies the entire box. The representation $v^\top K^{-1}v=\sup_w(2v^\top w-w^\top Kw)$ proves convexity in $q$. Thus a maximum over the box is attained at a vertex. One affine supporting function gives a rational lower bound on $p_0$ over the much smaller enclosure of $f$. The resulting outward bounds are $0.807567769697\le p_0\le0.807567769698$ and $p_+\le0.811893603078$ for $\delta=10^{-4}$.

| Calibration error half-width | Full-record power | Gain over the best ratio rule |
|---|---:|---:|
| ±10% | 100% | 95 percentage points |
| ±25% | 51.08–52.15% | 46.08–47.15 percentage points |
| ±50% | 32.27–32.91% | 27.27–27.91 percentage points |
| ±90% | 23.91–24.36% | 18.91–19.36 percentage points |

The table widens the [exact-rational numerical output](calibration_certificate.json) by rounding outward. Full power is guaranteed at least through $\eta=0.108687777075$. With the fifth reading and the same trace error, the earlier FCAA margin argument gives full power from the ratios alone, irrespective of the independent calibration noise. Thus under this law, the extra reading and the joint use of peak and calibration both allow full power in these two measurement protocols. Comparing their acquisition costs is the separate design question.

The proportional and same-mean controls show that, in this regime, retaining just one of absolute trace scale and plateau information leaves a null observationally equivalent. This is a fixed-target result for bounded relative errors. Additive errors can leak amplitude information into ratio distributions. The gain elsewhere in the infinite-spectrum class and under other error laws remains open. The next mathematical discriminator is how the plateau gap and attainable gain vary across the FCAA family, without importing external observations.

## Consultation

GPT-6.2 Astra and Claude Fable 5.2 confirmed the two controls and the box enlargement. Astra proposed a conservative plateau cap of 0.84. Fable identified why an upper cap requires the two-mode rank constraint in the presence of invisible rate limits. The finite vertex argument above improves the cap to 0.811893603078 using the parent certificate. Capsule · Astra · Fable
