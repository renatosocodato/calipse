# Calibration in Peak-Normalized Spectral Exclusion

## Abstract

Can a plateau calibration compensate for peak normalization? With $2n$ readings under common multiplicative errors, an $n$-mode response can reproduce the joint law of the stored peak-normalized ratios and an independent plateau calibration. In an analytic half-order creep example, relative reading errors are bounded by 0.01% and the additive uniform calibration half-width is 25% of the target plateau. At a 5% false-exclusion ceiling, saving the peak raises optimal four-reading power from 5% to 43.49% under uniform reading errors. At that reading tolerance, five ratios alone give 100% power and zero false-exclusion risk. Bounds under relative uniform, additive uniform, and Gaussian calibration give precision requirements.

**Keywords:** composite null, exponential mixtures, fractional creep, measurement error, power bounds.

## 1. Introduction

A creep instrument records strain over a short window. It may store the readings as ratios to their observed maximum and measure equilibrium strain in a separate calibration experiment. The observed peak and the equilibrium plateau answer different questions. One sets the scale of the stored trace. The other describes how far the specimen eventually deforms. If the task is to rule out a response with at most two relaxation modes, is it worth saving the peak as well as the ratios?

We answer this question by comparing the two records at the same upper limit on false exclusion. Two finite-mode responses explain the result. One matches all the absolute means in the short window and reaches a lower plateau than the target. Scaling that response to the target plateau preserves its ratios. With the specified errors, the scaled response then reproduces the joint distribution of the ratios and the plateau calibration. Saving the peak restores the absolute readings. The same-mean rival then bounds how much power any valid test can achieve. The gap between its plateau and the target plateau determines what the calibration can resolve.

The comparison extends to $2n$ readings and a null with at most $n$ modes. Retaining the peak is known to preserve information because it allows recovery of the original readings [@Blackwell1953]. Our result quantifies how much exclusion power that extra scalar can restore. Finite exponential sums are widely used to approximate relaxation responses [@LamSoChan2020] and can be fitted on the original measurement scale [@PottsTasche2013]. Here we use their moment geometry [@KarlinStudden1966; @Huybrechs2022] to construct the matching responses and a bound that controls false exclusion over the entire null class. The measurement model and power result come first. An analytic creep example then translates the bounds into acquisition choices. Supplementary Section S1 gives the matching and separation arguments.

## 2. Materials and Methods

### 2.1 Responses and measurement records

Fix $n\ge1$ and reading times $0<t_1<\cdots<t_L$. The target has plateau $A>0$ and means
$$
f_j=A\int(1-e^{-ut_j})\,d\sigma(u),
$$
where $\sigma$ is a probability law with infinite support on positive rates. A null response has means $q_j=\sum_{i=1}^{n}a_i(1-x_i^{t_j})$ for $a_i\ge0$ and $x_i\in[0,1]$ in a fixed time unit, with calibration parameter $P=\sum_i a_i>0$. Zero weights and coincident nodes allow fewer than $n$ visible modes. The endpoint $x_i=0$ gives a jump. At $x_i=1$ the amplitude counts toward $P$ as a limit of positive-rate plateaus and contributes nothing to the finite-time means. Supplementary Section S1.1 details the endpoint convention.

With a known zero baseline, the instrument reads $Y_j=\mu_j(1+\delta U_j)$, where $\mu=f$ or $q$, $0\le\delta<1$, and the $U_j$ are independent uniforms on $[-1,1]$. Write $M=\max_jY_j$ for the observed peak and $N(Y)=Y/M$ for $M>0$. Set $N(Y)=0$ when $M=0$. Positive-peak ratio records have maximum one, so the two cases are distinguishable. The ratio record is $(N(Y),C)$ and the full record is $(Y,C)$, where $C$ is an independent plateau calibration. Saving $M$ with the ratios recovers $Y$, including the all-zero case.

We compare procedures at the same false-exclusion ceiling $\alpha$, with $0<\alpha<1$. False-exclusion risk is the supremum of the probability of exclusion over all null responses. Power is the probability of exclusion at the specified target. The worked example uses $\alpha=0.05$.

### 2.2 Calibration laws and a valid decision rule

We compare relative uniform, additive uniform, and additive Gaussian calibrations:
$$
C=P+\sqrt3\,sP V,\qquad
C=P+\sqrt3\,sA V,\qquad
C=P+sA Z,
$$
where $V$ is uniform on $[-1,1]$, $Z$ is standard normal, $s>0$, and $P=A$ under the target. The relative law requires $\sqrt3\,s<1$. All three have calibration standard deviation $sA$ at the target. The two additive scales stay fixed in measurement units across null responses. The relative scale changes with $P$. The scale of either additive law is specified in physical units before testing. We write it relative to the reference plateau $A$ to compare designs.

To test a finite-mode response, first ask which null means could have produced the observed readings. The simultaneous reading-error bound puts those means in
$$
\prod_j[Y_j/(1+\delta),\,Y_j/(1-\delta)].
$$
Any measurable upper bound $S(Y)$ on the plateaus in this box gives a cutoff for calibration. Exclude when $C$ exceeds the calibration $(1-\alpha)$ quantile at $S(Y)$. An empty compatibility set permits exclusion on the trace alone whenever the emptiness check is measurable. A zero peak or the absence of a finite cap permits abstention. With probability one under each null, its true mean is in the box. Since the calibration quantile increases with the plateau, rejection is then contained in the true null's upper calibration tail. This controls marginal risk for each null with the specified calibration marginal, even under dependence. Independence also gives control conditional on the trace. If coverage can fail with probability at most $\varepsilon$ uniformly over the null, a calibration tail of size $\alpha$ yields risk at most $\alpha+\varepsilon$. Restricting the null to a data-compatible set is related to nuisance-parameter maximization in exact testing [@BergerBoos1994]. The formal power result below uses a prespecified window. The supplement gives the observed-box calculation.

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

For noisy readings the prespecified window is $W_\delta(f)=\prod_j[(1-\delta)f_j,(1+\delta)f_j]$. Every admissible target trace lies in this window. The lower bound uses the support of the reading errors and does not require the probability of entering the window under a null. A null can enter it only if its mean lies in $\prod_j[f_j/r_\delta,r_\delta f_j]$, with $r_\delta=(1+\delta)/(1-\delta)$. Let $\bar p_\delta$ be a certified upper bound on the plateaus of such null means in units of $A$. Rejecting in the window above the calibration cutoff at $A\bar p_\delta$ controls risk over the full null and gives the lower power bound when $\bar p_\delta<1$. Thus
$$
\begin{cases}
B(\bar p_\delta,s), & \bar p_\delta<1,\\
\alpha, & \bar p_\delta\ge1
\end{cases}
\quad\le\quad \text{optimal full-record power}\quad\le\quad B(p_0,s).
$$
Independent randomization supplies the bound $\alpha$ if the cap fails to certify a gain. At uniform reading times, the cap comes from a Schur complement when the vertex matrices pass the positive-definiteness check. The observed-box rule also guarantees the same lower bound whenever this check passes for the enlarged target box. Every target observation then has its compatibility box contained in the enlarged target box. Its vertex check passes and its cap is no greater than $A\bar p_\delta$. This rule takes the readings, the relative error bound and the instrument calibration law as inputs. The target curve is used to evaluate its power. The supplement gives the derivation.

The normalized plateau gap $\omega=1-p_0$ determines exact-trace gain at fixed calibration. For uniform times $t_j=jh$, it is also the endpoint mass of a quadrature rule. Writing $\sigma_h$ for the law of $x=e^{-hu}$ gives $\omega=\min_{\deg r\le n,\,r(1)=1}\int r(x)^2\,d\sigma_h(x)$. The gap can be arbitrarily small. For example, $P_0\ge f_{2n}$, and a sufficiently late final reading approaches $A$. At fixed nonzero calibration noise, the exact-trace gain therefore has no positive lower bound over the whole family.

### 3.2 Saving the peak or taking a fifth reading

Consider a maintained positive stress step applied to a fractional Kelvin–Voigt specimen at rest. The analytic half-order response is $f(t)/A=1-\exp(k^2t)\operatorname{erfc}(k\sqrt t)$, where $A$ is the equilibrium strain and $k$ has units of inverse square-root time [@MainardiSpada2011]. We use $n=2$ and equally spaced times $t_j=jh$. At the reference scale $\kappa=k\sqrt h=1$, the target and the same-mean rival share the four reading means in Figure 1a. Figure 1b divides the target and the same-plateau proportional rival by their respective largest means in the four-reading window. Their ratios coincide.

The same-mean plateau is about $0.80757A$, and the noisy-trace certificate caps compatible plateaus at $0.81189362A$. With relative reading-error half-width 0.01% and additive uniform calibration of half-width $0.25A$ (SD approximately 14.43% of $A$), saving the peak raises optimal four-reading power from 5% to 43.49% at the same 5% false-exclusion ceiling (Figure 1c). The target-window test attains the upper bound by using the cutoff $P_0+0.225A$. The same-mean rival attains size 5%. Other null means miss part of the window under uniform reading errors. This loss of overlap offsets any rise in their calibration tail. The observed-box rule gives a separate guarantee of at least 42.62% using only the support of the reading errors and the specified calibration law. A fifth equally spaced reading gives a different acquisition option. Under the specified reading errors, a test based on the five ratios alone has power one and zero false-exclusion risk over the two-mode null. It uses no plateau calibration. The certificate gives a sufficient half-width of 0.011875549% per reading for that five-reading test (Supplementary Section S1.3). These results use an analytic response and specified measurement errors.

![Four-read overlap and fifth-reading power for the half-order step](figures/peak_information.pdf)

*Figure 1. The value of saving the peak or taking a fifth reading at $\kappa=1$. (a) The analytic target and the same-mean rival coincide at the four marked means. Dotted lines mark their plateaus. (b) Open circles (target) and plus signs (same-plateau proportional rival) coincide after each set of means is divided by its own peak. (c) At four readings, both records include independent additive uniform calibration of half-width $0.25A$. At a 5% false-exclusion ceiling over the two-mode null, optimal target power is 5% for the ratio record (attained by randomization) and 43.49% for the full record under independent uniform reading errors. At five equally spaced readings, the ratios alone give unit power and zero risk. The relative reading-error half-width is $10^{-4}$ in both comparisons.*

### 3.3 Calibration precision and trace tolerance

Supplementary Section S2 gives the calibration proofs. The bounds use the likelihood calculation in Section S2.1 and the plateau cap in Section S2.2. Figure 2a–c compares the three laws at equal calibration SD at each of three target scales, $\kappa=0.5,1,2$. Equal target SD can lead to different power. At $\kappa=1$ and an SD of 8.5% of $A$, the Gaussian power bounds are 71.50–73.21% and the additive uniform bounds are 68.88–70.36%. At an SD of 14.5%, the additive uniform bounds are 42.44–43.32% and the Gaussian bounds are 36.40–37.54%. These brackets use a relative reading-error half-width of $10^{-4}$.

The bounds shown here use only the support of the reading errors for the lower envelope. The reversal also occurs in the exact-trace comparison (Figure 2d). For the two additive laws, write $u=\omega/s$. At the 5% false-exclusion ceiling their powers agree at $u=0$ and cross twice at positive $u$. Gaussian power is higher between the two crossings. The relative uniform law also changes the calibration variance at the matched null. Its power includes an extra term $(1-p)(1/2-\alpha)$ before saturation. Supplementary Section S2.3 gives the crossing calculation. Section S2.4 shows how trace overlap makes the upper bound attainable in the reference experiment.

![Calibration-law comparison at three analytic step scales](figures/calibration_power.pdf)

*Figure 2. Power at matched target calibration SD for (a) $\kappa=0.5$, (b) $\kappa=1$, and (c) $\kappa=2$. Lines evaluate the exact-trace formulas at the midpoint of the numerical enclosure of $1-p_0$. Bands show power brackets evaluated on a grid with relative reading-error half-width $10^{-4}$. The horizontal dotted line marks the ratio-record ceiling. The guides in (b) mark target SDs of 8.5% and 14.5%. (d) Exact-trace Gaussian minus additive uniform power against the standardized plateau gap. Shading in (d) indicates where Gaussian power is higher. The false-exclusion ceiling is 5% throughout.*

Figure 3a shows how reading tolerance affects the gain certified by the Schur bound. At $\kappa=1$ with additive uniform calibration half-width $0.25A$, the certified gain is at least 37.62 percentage points at 0.01% trace error and at least 21.628 points at 0.1%. The exact corner checks locate the transition within 0.13770–0.13773% relative error. The certificate stops guaranteeing a gain near 0.1377%. The upper power bound remains above 5%. The transition locates the limit of this support-based certificate, while the power of a rule that uses the probability of trace overlap may still exceed 5%.

Figure 3b turns the power brackets into specifications for 80% power. At $\kappa=1$ and relative reading-error half-width $10^{-4}$, the calibration SD threshold lies between 8.16% and 8.38% of $A$ for the relative uniform law, 7.24% and 7.41% for the additive uniform law, and 7.56% and 7.74% for the Gaussian law. The envelopes decrease or stay flat as SD increases. The left endpoints guarantee the desired power, and above the right endpoints it is unattainable under the corresponding model. For example, at an SD of 8% the relative uniform law guarantees 80% power with four readings and the peak saved. Under both additive laws the upper bound is below 80%.

![Trace-error sensitivity and calibration specifications for 80 percent power](figures/design_limits.pdf)

*Figure 3. (a) Power bounds at $\kappa=1$ with additive uniform calibration of half-width $0.25A$. The staircase extends the lower bounds at certified error widths to smaller errors. The corner check locates where the Schur certificate ceases to guarantee a gain. (b) Bounds on the supremum of target calibration SDs that permit 80% power. Filled endpoints guarantee 80% power at or below the indicated SD. SDs above the open endpoints are ruled out. Markers at a given step scale are offset for legibility. The guide marks 8% SD. Panel (b) uses relative reading-error half-width $10^{-4}$. Both panels use a 5% false-exclusion ceiling.*

## 4. Discussion

Saving the observed peak adds one number to a normalized trace. In this experiment its value depends on whether the plateau calibration can resolve the gap to a finite-mode response that fits the short absolute trace. A fifth reading can provide separation through shape, as it does for the reference step. These results distinguish the information supplied by a saved scalar from the information supplied by a new reading. At the reference tolerance a fifth reading replaces the need to retain the peak or calibrate the plateau for this particular exclusion task. Outside that certified five-reading region, the acquisition choice depends on the reading tolerance, calibration law and acquisition costs.

The guarantees use a known baseline and a simultaneous bound on relative reading error. The five-reading separation allows arbitrary dependence across readings within that bound. The calibration law governs the power calculations. Independence of calibration and the short trace underlies the noisy full-record upper envelope. A common error source can reveal information about calibration error in the absolute trace, and additive reading error can make ratio dispersion informative about scale. For a specimen study, baseline, trace coverage, plateau observability, and calibration tails require checks in independent acquisitions at the intended settings. Trace error and plateau calibration uncertainty refer to different measurement tasks [@JCGM2008]. Excluding a two-mode response leaves higher-order finite spectra possible.

## Supplementary Material

The technical supplement proves the matching, stability, and separation results and derives the calibration power and precision certificates. The replication archive contains the analytic inputs and Python scripts that verify the four- and five-reading results in Figure 1 from rational enclosures and regenerate all three figures. Supplementary Section S3 identifies the results checked in Lean 4 and the scope of the figure reproduction.

## Data Availability Statement

The paper uses analytic inputs. The numerical inputs for the three figures and the rational reading enclosures for the Figure 1 checks are included in the companion replication archive.

## Code Availability

The replication archive supplied for review contains the numerical code and instructions for reproducing the results.

## References
