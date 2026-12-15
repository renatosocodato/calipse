"""Render CALIPSE calibration specifications and trace-error sensitivity."""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
import json

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

from certify_calibration import ALPHA, HERE
from plot_calibration_power import LAWS


TRACE_WIDTHS_PERCENT = (0, 0.01, 0.1, 0.1377078247, 0.16)
TRACE_POWER_LOWER = (0.4262, 0.4262, 0.26628, 0.050004, float(ALPHA))
TRACE_POWER_UPPER = 0.4349
SCHUR_CORNER_WIDTH_PERCENT = 0.1377229310


def load_certificate(name):
    return json.loads((HERE / name).read_text())


def trace_panel(ax):
    # Endpoints in percent per reading, with power represented as a probability.
    # Their order and values are checked against the Lean declarations.
    x, lower, upper = TRACE_WIDTHS_PERCENT, TRACE_POWER_LOWER, TRACE_POWER_UPPER
    ax.fill_between(x, lower, upper, step="pre", color="#A44300", alpha=0.16, linewidth=0)
    ax.step(x, lower, where="pre", color="#A44300", lw=1.35)
    ax.axhline(upper, color="#A44300", lw=1.15, ls="--")
    ax.axhline(float(ALPHA), color="#565F68", lw=1, ls=(0, (1.2, 2.2)))
    ax.set(xlim=(0, 0.16), ylim=(0, 0.51),
           xlabel="Trace error half-width (% per reading)",
           ylabel="Exclusion power bounds", title=r"Trace-error sensitivity, $\kappa=1$")
    ax.set_xticks([0, 0.04, 0.08, 0.12, 0.16], ["0", "0.04", "0.08", "0.12", "0.16"])
    ax.set_yticks([0, 0.05, 0.2, 0.35, 0.5], ["0%", "5%", "20%", "35%", "50%"])
    ax.axvline(SCHUR_CORNER_WIDTH_PERCENT, color="#526373", ls=(0, (3, 2)), lw=0.9)
    ax.text(SCHUR_CORNER_WIDTH_PERCENT - 0.003, 0.404, "Schur cap reaches A",
            ha="right", va="top", fontsize=7.4, color="#384653")
    ax.annotate(f"{lower[2]:.3%}", xy=(x[2], lower[2]), xytext=(-5, -12),
                textcoords="offset points", ha="right", color="#823800", fontsize=7.5)
    ax.annotate(f"{lower[3]:.4%}", xy=(0.12, lower[3]), xytext=(-8, 14),
                textcoords="offset points", ha="right", color="#823800", fontsize=7.5,
                arrowprops={"arrowstyle": "-", "color": "#823800", "lw": 0.7})
    ax.scatter([x[1], x[2], x[3]], lower[1:4], color="#A44300", s=9, zorder=4)
    ax.grid(axis="y", color="#E4E9EF", lw=0.55)


def rounded_precision_interval(values):
    lo, hi = map(Decimal, values)
    return (lo.quantize(Decimal("0.01"), rounding=ROUND_FLOOR),
            hi.quantize(Decimal("0.01"), rounding=ROUND_CEILING))


def precision_panel(ax):
    source = load_certificate("precision_budget_certificate.json")
    keys = ("uniform-relative", "uniform-additive", "gaussian-additive")
    for group, case in enumerate(source["cases"]):
        for offset, key, shape, (_, color, _) in zip(
            (0.24, 0, -0.24), keys, ("o", "s", "D"), LAWS, strict=True
        ):
            bracket = case["threshold_sd_percent_of_target"][key]
            lo, hi = map(float, rounded_precision_interval(bracket))
            y = group + offset
            ax.plot([lo, hi], [y, y], color=color, lw=1.15)
            ax.plot(lo, y, marker=shape, ms=3.4, mfc=color, mec=color)
            ax.plot(hi, y, marker=shape, ms=3.4, mfc="white", mec=color, mew=0.95)
            place_left = lo > 11
            ax.annotate(f"{lo:.2f}–{hi:.2f}", xy=(lo if place_left else hi, y),
                        xytext=(-6 if place_left else 6, 0), textcoords="offset points",
                        ha="right" if place_left else "left", va="center", color=color, fontsize=7.3,
                        bbox={"facecolor": "white", "pad": 0.2, "edgecolor": "none"})
    ax.axvline(8, color="#627181", lw=0.75, ls=(0, (2, 3)), zorder=0)
    ax.text(8.20, 2.31, "8% SD", color="#384653", fontsize=7.6)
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
    fig, axes = plt.subplots(1, 2, figsize=(7.35, 3.65))
    fig.subplots_adjust(left=0.09, right=0.983, bottom=0.30, top=0.89, wspace=0.31)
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
