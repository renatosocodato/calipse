"""Render CALIPSE calibration specifications and trace-error sensitivity."""

from fractions import Fraction
import json

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

from certify_calibration import ALPHA, HERE, bounds
from certify_trace_sensitivity import plateau_cap
from plot_calibration_power import LAWS


def load_certificate(name):
    return json.loads((HERE / name).read_text())


def trace_panel(ax):
    source = load_certificate("fcaa_four_moment_intervals.json")
    target = [
        (1 - Fraction(hi), 1 - Fraction(lo))
        for lo, hi in source["moment_intervals"][1:]
    ]
    half_width = Fraction("0.25")
    p0_lower, _ = bounds(target)
    upper = min(1, ALPHA + (1 - p0_lower) / (2 * half_width))
    deltas = [Fraction(j, 100000) for j in range(161)]
    x = [100 * float(delta) for delta in deltas]
    lower = []
    for delta in deltas:
        cap = plateau_cap(target, delta)
        gap = max(0, 1 - cap) if cap is not None else 0
        lower.append(float(min(1, ALPHA + gap / (2 * half_width))))
    upper = float(upper)
    assert all(float(ALPHA) <= value <= upper for value in lower)
    assert all(a >= b for a, b in zip(lower, lower[1:]))

    ax.fill_between(x, lower, upper, color="#A44300", alpha=0.16, linewidth=0)
    ax.plot(x, lower, color="#A44300", lw=1.35)
    ax.axhline(upper, color="#A44300", lw=1.15, ls="--")
    ax.axhline(float(ALPHA), color="#565F68", lw=1, ls=(0, (1.2, 2.2)))
    ax.set(xlim=(0, 0.16), ylim=(0, 0.51),
           xlabel="Trace error half-width (% per reading)",
           ylabel="Optimal exclusion power", title=r"Trace-error sensitivity, $\kappa=1$")
    ax.set_xticks([0, 0.04, 0.08, 0.12, 0.16], ["0", "0.04", "0.08", "0.12", "0.16"])
    ax.set_yticks([0, 0.05, 0.2, 0.35, 0.5], ["0%", "5%", "20%", "35%", "50%"])
    ax.annotate("Guaranteed gain\nreaches zero",
                xy=(0.13772, float(ALPHA)), xytext=(0.015, 0.083), fontsize=7.6,
                arrowprops={"arrowstyle": "-", "color": "#64748B", "lw": 0.7},
                color="#384653")
    ax.grid(axis="y", color="#E4E9EF", lw=0.55)


def precision_panel(ax):
    source = load_certificate("precision_budget_certificate.json")
    keys = ("uniform-relative", "uniform-additive", "gaussian-additive")
    for group, case in enumerate(source["cases"]):
        for offset, key, shape, (_, color, _) in zip(
            (0.19, 0, -0.19), keys, ("o", "s", "D"), LAWS, strict=True
        ):
            lo, hi = map(float, case["threshold_sd_percent_of_target"][key])
            y = group + offset
            ax.plot([lo, hi], [y, y], color=color, lw=1.15)
            ax.plot(lo, y, marker=shape, ms=3.4, mfc=color, mec=color)
            ax.plot(hi, y, marker=shape, ms=3.4, mfc="white", mec=color, mew=0.95)
    ax.axvline(8, color="#627181", lw=0.75, ls=(0, (2, 3)), zorder=0)
    ax.text(8.20, 2.31, "8% SD example", color="#384653", fontsize=7.6)
    ax.set(xlim=(3.25, 16.4), ylim=(-0.41, 2.52),
           xlabel="Calibration SD at target (% of plateau)",
           ylabel=r"Step scale $\kappa$", title="Calibration for 80% power")
    ax.set_yticks(range(3), [case["kappa"] for case in source["cases"]])
    ax.set_xticks([4, 8, 12, 16])
    ax.grid(axis="x", color="#E4E9EF", lw=0.55)


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 8.5, "pdf.fonttype": 42,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.edgecolor": "#64748B", "axes.labelcolor": "#17212A",
        "xtick.color": "#384653", "ytick.color": "#384653",
    })
    fig, axes = plt.subplots(1, 2, figsize=(7.35, 3.32))
    fig.subplots_adjust(left=0.09, right=0.983, bottom=0.33, top=0.88, wspace=0.31)
    for letter, ax, draw in zip("ab", axes, (trace_panel, precision_panel), strict=True):
        draw(ax)
        ax.text(0, 1.035, letter, transform=ax.transAxes,
                ha="left", va="bottom", fontweight="bold", fontsize=10)
        ax.set_axisbelow(True)
        ax.tick_params(length=3, pad=2)
    fig.legend(handles=[
        Patch(facecolor="#F1DED1", label="Power bracket (a)"),
        *[Line2D([], [], color=color, marker=shape, ls="none", ms=3.4, label=law)
          for shape, (law, color, _) in zip(("o", "s", "D"), LAWS, strict=True)],
    ], loc="lower center", bbox_to_anchor=(0.522, 0.105), ncol=4, frameon=False,
        handlelength=1.6, columnspacing=1.1)
    fig.legend(handles=[
        Line2D([], [], color="#384653", marker="o", ls="none", ms=3.5,
               label="Filled: guaranteed at or below"),
        Line2D([], [], color="#384653", marker="o", mfc="white", ls="none", ms=3.5,
               label="Open: unattainable above"),
    ], loc="lower center", bbox_to_anchor=(0.523, 0.022), ncol=2, frameon=False,
        handlelength=1.05, columnspacing=1.4)
    output = HERE / "figures"
    output.mkdir(exist_ok=True)
    fig.savefig(output / "design_limits.png", dpi=400)
    fig.savefig(output / "design_limits.pdf", metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
