"""Render CALIPSE power curves from the FCAA plateau enclosures."""

import json
from fractions import Fraction
from math import sqrt
from pathlib import Path
from statistics import NormalDist

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from matplotlib.ticker import PercentFormatter

HERE = Path(__file__).resolve().parent
NORMAL = NormalDist()
LAWS = (
    ("Relative uniform", "#286491", "-"),
    ("Additive uniform", "#A44300", "--"),
    ("Additive Gaussian", "#007669", "-."),
)


def calibration_power(s, gap, alpha, normal_cutoff):
    """Power for the three laws at a common target SD divided by A."""
    if s == 0:
        return (1.0, 1.0, 1.0)
    half_width = sqrt(3) * s
    if not 0 < half_width < 1:
        raise ValueError("Relative uniform calibration requires sqrt(3) s < 1.")
    uniform_gain = gap / (2 * half_width)
    return (
        min(1.0, alpha + uniform_gain + gap * (0.5 - alpha)),
        min(1.0, alpha + uniform_gain),
        NORMAL.cdf(gap / s - normal_cutoff),
    )


def main():
    source = json.loads((HERE / "family_certificate.json").read_text())
    alpha = float(Fraction(source["false_exclusion_ceiling"]))
    normal_cutoff = NORMAL.inv_cdf(1 - alpha)
    sd_values = [j / 1000 for j in range(351)]
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.5,
        "pdf.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.edgecolor": "#64748B",
        "axes.labelcolor": "#17212A",
        "xtick.color": "#384653",
        "ytick.color": "#384653",
    })

    fig, axes = plt.subplots(2, 2, figsize=(7.35, 5.64))
    fig.subplots_adjust(left=0.12, right=0.982, bottom=0.235, top=0.91, wspace=0.33, hspace=0.50)
    for letter, ax, case in zip("abc", axes.flat[:3], source["cases"], strict=True):
        exact_lo, exact_hi = map(float, case["endpoint_mass"])
        cap_gap = 1 - float(case["largest_enclosed_null_plateau"])
        assert 0 < cap_gap <= exact_lo <= exact_hi < 1
        exact_gap = (exact_lo + exact_hi) / 2
        lower = [calibration_power(s, cap_gap, alpha, normal_cutoff) for s in sd_values]
        upper = [calibration_power(s, exact_hi, alpha, normal_cutoff) for s in sd_values]
        exact = [calibration_power(s, exact_gap, alpha, normal_cutoff) for s in sd_values]
        for j, (_, color, line_style) in enumerate(LAWS):
            lo = [r[j] for r in lower]
            hi = [r[j] for r in upper]
            center = [r[j] for r in exact]
            assert all(alpha <= a <= b <= c <= 1 for a, b, c in zip(lo, center, hi))
            assert all(a >= b for a, b in zip(center, center[1:]))
            ax.fill_between(sd_values, lo, hi, color=color, alpha=0.30, linewidth=0)
            ax.plot(sd_values, center, color=color, linestyle=line_style, linewidth=1.15)
        ax.axhline(alpha, color="#565F68", linestyle=(0, (1.2, 2.2)), linewidth=1)
        if letter == "b":
            for readout_sd in (0.085, 0.145):
                ax.axvline(readout_sd, color="#8C98A3", linewidth=0.65,
                           linestyle=(0, (2, 3)), zorder=0)
                ax.text(readout_sd, 1.020, f"{100 * readout_sd:g}%",
                        transform=ax.get_xaxis_transform(), ha="center",
                        va="bottom", fontsize=7, color="#384653")
        ax.set_title(rf"$\kappa={case['kappa']}$", y=1.12, pad=0, fontsize=9.5)
        ax.text(0.0, 1.12, letter, transform=ax.transAxes, ha="left",
                va="bottom", fontweight="bold", fontsize=10)
        ax.set_xlim(0, 0.35)
        ax.set_ylim(0, 1.045)
        ax.set_xticks([0, 0.1, 0.2, 0.3])
        ax.set_yticks([0, 0.25, 0.5, 0.75, 1])
        ax.xaxis.set_major_formatter(PercentFormatter(xmax=1, decimals=0))
        ax.yaxis.set_major_formatter(PercentFormatter(xmax=1, decimals=0))
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#E4E9EF", linewidth=0.6)
        ax.tick_params(length=3, pad=2)
        ax.set_xlabel("Calibration SD at target (% of plateau)")

    for ax in axes.flat[:3]:
        ax.set_ylabel("Power to exclude ≤2 modes")
    contrast = axes[1, 1]
    standardized_gaps = [j / 100 for j in range(601)]
    differences = [
        NORMAL.cdf(u - normal_cutoff) - min(1, alpha + u / (2 * sqrt(3)))
        for u in standardized_gaps
    ]
    contrast.plot(standardized_gaps, differences, color="#303440", linewidth=1.2)
    contrast.fill_between(standardized_gaps, 0, differences,
                          where=[d >= 0 for d in differences],
                          interpolate=True, color="#007669", alpha=0.19, linewidth=0)
    contrast.axhline(0, color="#64748B", linestyle=(0, (1.2, 2.2)), linewidth=1)
    contrast.text(0.0, 1.12, "d", transform=contrast.transAxes,
                  va="bottom", fontweight="bold", fontsize=10)
    contrast.set_title("Additive-law contrast", y=1.12, pad=0, fontsize=9.5)
    contrast.set(xlim=(0, 6), ylim=(-0.092, 0.04),
                 xlabel=r"Plateau gap / calibration SD, $u=\omega/s$",
                 ylabel="Gaussian − uniform power (pp)")
    contrast.set_yticks([-0.08, -0.04, 0, 0.04], ["−8", "−4", "0", "4"])
    contrast.grid(axis="y", color="#E4E9EF", linewidth=0.6)
    contrast.set_axisbelow(True)
    handles = [
        Line2D([], [], color=color, linestyle=style, linewidth=1.15, label=law)
        for law, color, style in LAWS
    ]
    handles.append(Line2D([], [], color="#565F68", linestyle=(0, (1.2, 2.2)),
                          linewidth=1, label="Ratio-record power ceiling"))
    fig.legend(handles=handles, loc="lower center", bbox_to_anchor=(0.533, 0.065),
               ncol=4, frameon=False, handlelength=2.1, columnspacing=1.2)
    fig.legend(handles=[Patch(facecolor="#CBD4DB", edgecolor="none",
                              label="Power bounds with 0.01% reading error")],
               loc="lower center", bbox_to_anchor=(0.533, 0.014), frameon=False,
               handlelength=1.35)
    output = HERE / "figures"
    output.mkdir(exist_ok=True)
    fig.savefig(output / "calibration_power.png", dpi=400)
    fig.savefig(output / "calibration_power.pdf", metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
