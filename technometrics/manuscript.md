# Calibration in Peak-Normalized Spectral Exclusion

## Abstract

How much power is lost when a creep instrument stores only ratios to the observed peak? With $2n$ readings subject to independent uniform relative errors, an $n$-mode response reproduces the joint distribution of the ratios and an independent plateau calibration. In a half-order creep example, we test a null of at most two modes. Reading errors are bounded by 0.01%, and additive uniform calibration has half-width 25% of the target plateau. At a 5% false-exclusion ceiling, saving the peak raises optimal four-reading power from 5% to 43.49% for a prespecified target. A rule using only the observed trace and instrument specifications to set the calibration cutoff guarantees at least 42.62% power. At the same reading tolerance, five ratios alone give 100% power and zero false-exclusion risk. We derive calibration precision requirements under three error laws.

**Keywords:** composite null, exponential mixtures, fractional creep, measurement error, power bounds.

## 1. Introduction

A creep instrument records strain over a short window. It may store the readings as ratios to their observed maximum and measure equilibrium strain in a separate calibration experiment. The observed peak and the equilibrium plateau answer different questions. One sets the scale of the stored trace. The other describes how far the specimen eventually deforms. If the task is to rule out a response with at most two exponential creep modes, is it worth saving the peak as well as the ratios?

We answer this question by comparing the two records at the same upper limit on false exclusion. Two finite-mode responses explain the result. One matches the target mean at every reading time and reaches a lower plateau. Scaling that response to the target plateau preserves its ratios. With the specified errors, the scaled response then reproduces the joint distribution of the ratios and the plateau calibration. Saving the peak restores the absolute readings. That first response then bounds how much power any valid test can achieve. The gap between its plateau and the target plateau determines what the calibration can resolve.

The comparison extends to $2n$ readings and a null with at most $n$ modes. The experiment with the peak retained is at least as informative as the ratio record because the original readings determine the ratios [@Blackwell1953]. Our result quantifies how much exclusion power that extra scalar can restore. Finite exponential sums are widely used to approximate relaxation responses [@LamSoChan2020] and can be fitted on the original measurement scale [@PottsTasche2013]. Here we use their moment geometry [@KarlinStudden1966; @Huybrechs2022] to construct the matching responses and a bound that controls false exclusion over the entire null class. For a half-order creep response, we determine when the same-mean rival sets the exact power limit even with noisy readings. We also give a cutoff that can be computed without specifying the target curve. Supplementary Section S1 gives the matching and separation arguments.

## 2. Materials and Methods

### 2.1 Responses and measurement records

Fix $n\ge1$ and reading times $0<t_1<\cdots<t_L$. The target has plateau $A>0$ and means
$$
f_j=A\int(1-e^{-ut_j})\,d\sigma(u),
$$
where $\sigma$ is a probability law with infinite support on positive rates. A null response has means $q_j=\sum_{i=1}^{n}a_i(1-x_i^{t_j})$ for $a_i\ge0$ and $x_i\in[0,1]$ in a fixed time unit, with calibration parameter $P=\sum_i a_i>0$. Zero weights and coincident nodes allow fewer than $n$ visible modes. The endpoint $x_i=0$ gives a jump. At $x_i=1$ the amplitude counts toward $P$ as a limit of positive-rate plateaus and contributes nothing to the finite-time means. Supplementary Section S1.1 details the endpoint convention.

With a known zero baseline, the instrument reads $Y_j=\mu_j(1+\delta U_j)$, where $\mu=f$ or $q$, $0\le\delta<1$, and the $U_j$ are independent uniforms on $[-1,1]$. Write $M=\max_jY_j$ for the observed peak and $N(Y)=Y/M$ for $M>0$. Set $N(Y)=0$ when $M=0$. Positive-peak ratio records have maximum one, so the two cases are distinguishable. The ratio record is $(N(Y),C)$ and the full record is $(Y,C)$, where $C$ is an independent plateau calibration. Saving $M$ with the ratios recovers $Y$, including the all-zero case.

We compare measurable tests, allowing independent randomization, at the same false-exclusion ceiling $\alpha$, with $0<\alpha<1$. False-exclusion risk is the supremum of the probability of exclusion over all null responses. Power is the probability of exclusion at the specified target. Optimal power is its supremum over tests that meet the ceiling. Abstention counts as a decision to retain the null. The worked example uses $\alpha=0.05$.

### 2.2 Calibration laws and a valid decision rule

The relative uniform, additive uniform, and additive Gaussian calibrations are, respectively,
$$
C=P+\sqrt3\,sP V,\qquad
C=P+\sqrt3\,sA V,\qquad
C=P+sA Z,
$$
where $V$ is uniform on $[-1,1]$, $Z$ is standard normal, $s>0$, and $P=A$ under the target. The relative law requires $\sqrt3\,s<1$. All three have calibration standard deviation $sA$ at the target. For the additive laws, the instrument specifies the SD in physical units before testing. This SD stays fixed across null responses. We express it as a fraction of $A$ to compare designs. For the relative law, the SD is $sP$.

To test a finite-mode response, first ask which null means could have produced the observed readings. The simultaneous reading-error bound puts those means in
$$
\prod_j[Y_j/(1+\delta),\,Y_j/(1-\delta)].
$$
Let $Q_{1-\alpha}(P)$ be the calibration quantile at plateau $P$. The observed-box rule computes a measurable upper bound $S(Y)$ on the plateaus of compatible nulls and excludes when $C>Q_{1-\alpha}(S(Y))$. The rule abstains at a zero peak or if it cannot certify a finite bound. With probability one under each null, its true mean is in the box. Since the calibration quantile increases with the plateau, rejection is then contained in the true null's upper calibration tail. This controls marginal risk for each null with the specified calibration marginal, even under dependence. Independence also gives control conditional on the trace. If coverage can fail with probability at most $\varepsilon$ uniformly over the null, a calibration tail of size $\alpha$ yields risk at most $\alpha+\varepsilon$. Restricting the null to a data-compatible set is related to nuisance-parameter maximization in exact testing [@BergerBoos1994]. The second rule below tests the calibration only when the trace lies in a prespecified target window.

## 3. Results

### 3.1 Power with and without the observed peak

At $L=2n$, one null response matches the absolute means and has $n$ visible modes. Its plateau is uniquely determined by the match and equals $P_0=Ap_0<A$ (Supplementary Section S1.2). We call it the **same-mean rival**. Scaling its amplitudes to plateau $A$ gives the **same-plateau proportional rival**. The latter has the target's observed ratios for every shared multiplicative error vector. At the same plateau the calibration has the same law, so under independence the joint ratio record is indistinguishable from that of the target. The argument also allows dependence when the joint law of the errors and calibration is shared across the pair. Any test that controls risk at the same-plateau rival has power at most $\alpha$. Independent randomization attains $\alpha$.

The full record retains the absolute readings. Here the same-mean rival reproduces the trace distribution, including when readings have relative error. Independence reduces the matched-pair likelihood comparison to calibration alone. Let $B(p,s)$ be the power at plateau $A$ of the upper-tail calibration test against plateau $Ap$, where $0<p\le1$. With $\Phi$ the standard normal cumulative distribution function, the three powers are
$$
\begin{aligned}
B_{\rm rel}(p,s)&=\min\{1,\ \alpha+(1-p)[(2\sqrt3\,s)^{-1}+1/2-\alpha]\},\\
B_{\rm add}(p,s)&=\min\{1,\ \alpha+(1-p)/(2\sqrt3\,s)\},\\
B_{\rm Gauss}(p,s)&=\Phi\big((1-p)/s-\Phi^{-1}(1-\alpha)\big).
\end{aligned}
$$
This gives $B(p_0,s)$ as an upper bound on full-record power. With exact readings, a test attains it by rejecting only at the target trace and only above the calibration cutoff at $P_0$. Every null that reaches that exact trace has plateau $P_0$.

For noisy readings the prespecified window is $W_\delta(f)=\prod_j[(1-\delta)f_j,(1+\delta)f_j]$. Every admissible target trace lies in this window. For a lower bound, it suffices to identify which nulls can enter the window. A null can enter it only if its mean lies in $\prod_j[f_j/r_\delta,r_\delta f_j]$, with $r_\delta=(1+\delta)/(1-\delta)$. Let $\bar p_\delta$ be a certified upper bound on the plateaus of such null means in units of $A$. Rejecting in the window above the calibration cutoff at $A\bar p_\delta$ controls risk over the full null and gives the lower power bound when $\bar p_\delta<1$. Thus
$$
\begin{cases}
B(\bar p_\delta,s), & \bar p_\delta<1,\\
\alpha, & \bar p_\delta\ge1
\end{cases}
\quad\le\quad \text{optimal full-record power}\quad\le\quad B(p_0,s).
$$
Independent randomization supplies the bound $\alpha$ if the cap fails to certify a gain. At uniform reading times, the cap comes from a Schur complement when the vertex matrices pass the positive-definiteness check. When the enlarged box passes this check and $\bar p_\delta<1$, the observed-box rule also guarantees power of at least $B(\bar p_\delta,s)$. Every target observation then has its compatibility box contained in the enlarged target box. Its vertex check passes and its cap is no greater than $A\bar p_\delta$. This rule takes the readings, the relative error bound and the instrument calibration law as inputs. The target curve is used to evaluate its power. The supplement gives the derivation.

The normalized plateau gap $\omega=1-p_0$ determines exact-trace gain at fixed calibration. For uniform times $t_j=jh$, it is also the endpoint mass of a quadrature rule. Writing $\sigma_h$ for the law of $x=e^{-hu}$ gives $\omega=\min_{\deg g\le n,\,g(1)=1}\int g(x)^2\,d\sigma_h(x)$. The gap can be arbitrarily small. For example, $P_0\ge f_{2n}$, and a sufficiently late final reading approaches $A$. At fixed nonzero calibration noise, the exact-trace gain therefore has no positive lower bound over the whole family.

### 3.2 Saving the peak or taking a fifth reading

Consider a maintained positive stress step applied to a fractional Kelvin–Voigt specimen at rest. The analytic half-order response is $f(t)/A=1-\exp(k^2t)\operatorname{erfc}(k\sqrt t)$, where $A$ is the equilibrium strain and $k$ has units of inverse square-root time [@MainardiSpada2011]. We use $n=2$ and equally spaced times $t_j=jh$. At the reference scale $\kappa=k\sqrt h=1$, the target and the same-mean rival share the four reading means in Figure 1a. Figure 1b divides the target and the same-plateau proportional rival by their respective largest means in the four-reading window. Their ratios coincide.

The same-mean rival reaches $P_0\approx0.80757A$. With a relative reading-error half-width of 0.01%, the enlarged box gives a plateau cap of $0.81189362A$. Suppose the independent additive uniform calibration has half-width $0.25A$ (SD approximately 14.43% of $A$). Saving the peak raises optimal four-reading power from 5% to 43.49% at the same 5% maximum false-exclusion risk (Figure 1c).

For a prespecified target, reject only if $Y\in W_\delta(f)$ and $C>P_0+0.225A$. This test rejects the same-mean rival with probability 5%, attaining its maximum null risk. Other null means enter the window less often. Under uniform reading errors, this loss of overlap offsets any increase in their calibration tail. The risk guarantee for this test applies after averaging over the readings.

Without a prespecified target, the analyst computes $S(Y)$ from the readings and uses the instrument’s additive calibration half-width $b$. The cutoff is $S(Y)+0.9b$. At the reference target, $b=0.25A$ and power is at least 42.62%. With independent uniform calibration, the false-exclusion risk is at most 5% even conditional on the trace. This guarantee requires only a bound on the reading errors.

A fifth equally spaced reading allows a test based on the ratios alone. It gives unit power and zero false-exclusion risk over the two-mode null at the reference tolerance. A relative error half-width of 0.011875549% per reading is sufficient for this test (Supplementary Section S1.3).

![Four-read overlap and fifth-reading power for the half-order step](../figures/peak_information.png)

*Figure 1. The value of saving the peak or taking a fifth reading at $\kappa=1$. (a) The analytic target and the same-mean rival coincide at the four marked means. Dotted lines mark their plateaus. (b) Open circles (target) and plus signs (same-plateau proportional rival) coincide after each set of means is divided by its own peak. (c) At four readings, both records include independent additive uniform calibration of half-width $0.25A$. At a 5% false-exclusion ceiling over the two-mode null, optimal target power is 5% for the ratio record (attained by randomization) and 43.49% for the full record under independent uniform reading errors. At five equally spaced readings, the ratios alone give unit power and zero risk. The relative reading-error half-width is $10^{-4}$ in both comparisons.*

### 3.3 Calibration precision and trace tolerance

Supplementary Section S2 gives the calibration proofs. The bounds use the likelihood calculation in Section S2.1 and the plateau cap in Section S2.2. Figure 2a–c compares the three laws at equal calibration SD at each of three target scales, $\kappa=0.5,1,2$. Equal target SD can lead to different power. At $\kappa=1$ and an SD of 8.5% of $A$, the Gaussian power bounds are 71.50–73.21% and the additive uniform bounds are 68.88–70.36%. At an SD of 14.5%, the additive uniform bounds are 42.44–43.32% and the Gaussian bounds are 36.40–37.54%. These brackets use a relative reading-error half-width of $10^{-4}$.

The lower envelope uses only the support of the reading errors. The reversal also occurs in the exact-trace comparison (Figure 2d). For the two additive laws, write $u=\omega/s$. At the 5% false-exclusion ceiling their powers agree at $u=0$ and cross twice at positive $u$. Gaussian power is higher between the two crossings. The relative uniform law also changes the calibration variance at the matched null. Its power includes an extra term $(1-p)(1/2-\alpha)$ before saturation. Supplementary Section S2.3 gives the crossing calculation. Supplementary Section S2.4 proves attainment of the four-reading upper bound at the reference calibration in Figure 1c.

![Calibration-law comparison at three analytic step scales](../figures/calibration_power.png)

*Figure 2. Power at matched target calibration SD for (a) $\kappa=0.5$, (b) $\kappa=1$, and (c) $\kappa=2$. Lines evaluate the exact-trace formulas at the midpoint of the numerical enclosure of $1-p_0$. Bands bound optimal power on a grid with relative reading-error half-width $10^{-4}$. Under the uniform errors of Figure 1c, the upper bound is attained at the reference calibration. At zero SD the curves show the limiting power. The horizontal dotted line in (a)–(c) marks the ratio-record ceiling. The guides in (b) mark target SDs of 8.5% and 14.5%. (d) Exact-trace Gaussian minus additive uniform power against the standardized plateau gap. Shading in (d) indicates where Gaussian power is higher. The false-exclusion ceiling is 5% throughout.*

Figure 3a shows how reading tolerance affects the gain guaranteed by the Schur bound. At $\kappa=1$ with additive uniform calibration of half-width $0.25A$, the gain is at least 37.62 percentage points at 0.01% relative reading error and at least 21.62 points at 0.10%. The Schur cap reaches $A$ between 0.13770% and 0.13773% error. This transition limits the guarantee based on error bounds alone. A test using window-entry probabilities can exploit additional information in the error law.

Figure 3b turns the power brackets into specifications for 80% power. At $\kappa=1$ and relative reading-error half-width $10^{-4}$, the calibration SD threshold lies between 8.16% and 8.38% of $A$ for the relative uniform law, 7.24% and 7.41% for the additive uniform law, and 7.56% and 7.74% for the Gaussian law. The envelopes decrease or stay flat as SD increases. The left endpoints guarantee the desired power, and above the right endpoints it is unattainable under the corresponding model. For example, at an SD of 8% the relative uniform law guarantees 80% power with four readings and the peak saved. Under both additive laws the upper bound is below 80%.

![Trace-error sensitivity and calibration specifications for 80 percent power](../figures/design_limits.png)

*Figure 3. (a) Power bounds at $\kappa=1$ with additive uniform calibration of half-width $0.25A$. The staircase extends each certified lower bound to smaller errors. The last step before the vertical guide is 5.0004%, visually indistinguishable from 5%. The dashed line gives the upper bound, attained to the displayed precision at 0.01% under uniform reading errors. (b) Bounds on the supremum of target calibration SDs that permit 80% power. Filled endpoints guarantee 80% power at or below the indicated SD. SDs above the open endpoints are ruled out. Markers at a given step scale are offset for legibility. The guide marks 8% SD. Panel (b) uses relative reading-error half-width $10^{-4}$. Both panels use a 5% false-exclusion ceiling.*

## 4. Discussion

With only $2n$ peak-normalized readings, improving the plateau calibration cannot raise power above the false-exclusion ceiling. The proportional rival has both the same plateau and the same distribution of stored ratios, so even setting $C=A$ for both responses leaves the records indistinguishable. Saving the peak makes the gap to the same-mean rival measurable through calibration. In the reference example, the observed-box guarantee lies within 0.87 percentage points of the optimum for a prespecified target. This small gap matters when the specimen's equilibrium strain and time scale are unknown before acquisition.

In the two-mode example, a fifth reading provides information about shape. At the reference tolerance, it suffices to exclude two modes without a separate plateau measurement. The tolerance derived for this procedure is sufficient. The comparison at larger reading errors depends on how accurately the instrument measures the trace and the plateau.

The guarantees use a known baseline and a simultaneous bound on relative reading error. The five-reading separation allows arbitrary dependence across readings within that bound. The calibration law governs the power calculations. Independence of calibration and the short trace underlies the noisy full-record upper envelope. A common error source can reveal information about calibration error in the absolute trace, and additive reading error can make ratio dispersion informative about scale. For a specimen study, baseline, trace coverage, plateau observability, and calibration tails require checks in independent acquisitions at the intended settings. Trace error and plateau calibration uncertainty refer to different measurement tasks [@JCGM2008]. Excluding a two-mode response leaves higher-order finite spectra possible.

## Supplementary Material

The technical supplement proves the matching, stability, and separation results and derives the calibration power and precision certificates. The replication archive contains the analytic inputs and Python scripts that verify the four- and five-reading results in Figure 1 from rational enclosures and regenerate all three figures. Supplementary Section S3 identifies the results checked in Lean 4 and the scope of the figure reproduction.

## Data Availability Statement

The paper uses analytic inputs. The numerical inputs for the three figures and the rational reading enclosures for the Figure 1 checks are included in the companion replication archive.

## Code Availability

The replication archive supplied for review contains the numerical code and instructions for reproducing the results.

## References
