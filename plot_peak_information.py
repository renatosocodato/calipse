"""Illustrate the exact four-reading rival and the certified fifth-reading contrast."""

from fractions import Fraction
import json
from math import erfc, exp, sqrt

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt

from certify_calibration import HERE
from certify_family import step_box

FOUR_READING_POWER_BOUNDS = (0.4262, 0.4349)
ADDITIVE_CALIBRATION_HALF_WIDTH = 0.25


def half_order(t):
    return 1 - exp(t) * erfc(sqrt(t))


def exact_rival():
    f1, f2, f3, f4 = [float((lo + hi) / 2) for lo, hi in step_box(Fraction(1))]
    d0, d1, d2, d3 = f1, f2 - f1, f3 - f2, f4 - f3
    denominator = d0 * d2 - d1**2
    node_sum = (d0 * d3 - d1 * d2) / denominator
    node_product = (d1 * d3 - d2**2) / denominator
    difference = sqrt(node_sum**2 - 4 * node_product)
    x0, x1 = (node_sum - difference) / 2, (node_sum + difference) / 2
    w0 = (d0 * x1 - d1) / (x1 - x0)
    w1 = d0 - w0
    a0, a1 = w0 / (1 - x0), w1 / (1 - x1)
    assert 0 < x0 < x1 < 1 and min(a0, a1) > 0

    def rival(t):
        return a0 * (1 - x0**t) + a1 * (1 - x1**t)

    assert all(abs(rival(j) - half_order(j)) < 1e-12 for j in range(1, 5))
    return rival, a0 + a1


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 8.3, "pdf.fonttype": 42,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.edgecolor": "#64748B", "axes.labelcolor": "#17212A",
        "xtick.color": "#384653", "ytick.color": "#384653",
    })
    target_color, rival_color, record_color = "#263540", "#725491", "#286491"
    fig, axes = plt.subplots(1, 3, figsize=(7.35, 3.14))
    fig.subplots_adjust(left=0.105, right=0.98, bottom=0.24, top=0.84, wspace=0.43)
    face_labels = ("Matched mean readings", "Ratios of means", "Four vs five readings")
    for letter, ax, title in zip("abc", axes, face_labels, strict=True):
        ax.text(0.0, 1.05, letter, transform=ax.transAxes,
                ha="left", va="bottom", fontweight="bold", fontsize=10)
        ax.set_title(title, fontsize=9.4, x=0.57)
        ax.tick_params(length=3, pad=2)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#E4E9EF", lw=0.55)

    rival, plateau = exact_rival()
    times = [j / 20 for j in range(361)]
    times_read = [1, 2, 3, 4]
    ax = axes[0]
    ax.plot(times, [half_order(t) for t in times], color=target_color, lw=1.35, label="Target")
    ax.plot(times, [rival(t) for t in times], color=rival_color, lw=1.30, ls="--", label="Same-mean rival")
    ax.axhline(1, color=target_color, lw=0.75, ls=":")
    ax.axhline(plateau, color=rival_color, lw=0.75, ls=":")
    ax.scatter(times_read, [half_order(t) for t in times_read],
               color=target_color, s=12, zorder=5)
    ax.set(xlim=(0, 18), ylim=(0, 1.06), xticks=[0, 4, 10, 18],
           xlabel="Time / reading interval", ylabel="Mean / target plateau")
    ax.legend(loc="lower right", fontsize=7.6, frameon=False, handlelength=1.4)

    ax = axes[1]
    ax.plot(times_read, [half_order(t) / half_order(4) for t in times_read],
            color=target_color, lw=0.8, marker="o", ms=6.2, mfc="white", mew=1.0)
    proportional_means = [rival(t) / plateau for t in times_read]
    ax.scatter(times_read, [mean / max(proportional_means) for mean in proportional_means],
               color=rival_color, marker="+", s=20, linewidths=1.0, zorder=4)
    ax.set(xlim=(0.7, 4.3), ylim=(0.72, 1.05), xticks=times_read,
           xlabel="Reading index", ylabel="Mean / peak mean")

    ax = axes[2]
    five = json.loads((HERE / "five_reading_certificate.json").read_text())
    assert five["power_for_half_order_target"] == 1
    attained_power = 0.05 + (1 - plateau) / (2 * ADDITIVE_CALIBRATION_HALF_WIDTH)
    ax.scatter(0.87, 0.05, marker="o", facecolors="white",
               edgecolors=target_color, s=26, label="Ratios + calibration")
    ax.scatter(1.13, attained_power, marker="s", color=record_color, s=15,
               label="Peak also saved")
    ax.annotate(f"{attained_power:.2%}", xy=(1.13, attained_power),
                xytext=(1.31, 0.455), color=record_color, fontsize=7.1, va="center",
                arrowprops={"arrowstyle": "-", "color": record_color, "lw": 0.7})
    ax.scatter(2, 1, marker="D", color=target_color, s=19)
    ax.annotate("5%", xy=(0.87, 0.05), xytext=(0.87, 0.11), ha="center",
                color=target_color, fontsize=7.1)
    ax.text(2, 0.935, "Ratios alone", ha="center", va="top",
            color=target_color, fontsize=7.1)
    ax.set(xlim=(0.62, 2.37), ylim=(0, 1.075), xticks=[1, 2], xlabel="Number of readings",
           ylabel="Optimal target power", yticks=[0, 0.25, 0.5, 0.75, 1])
    ax.set_xticklabels(["4", "5"])
    ax.set_yticklabels(["0%", "25%", "50%", "75%", "100%"])
    ax.legend(loc="lower right", fontsize=7.5, frameon=False, handlelength=1.05)

    output = HERE / "figures"
    output.mkdir(exist_ok=True)
    fig.savefig(output / "peak_information.png", dpi=400)
    fig.savefig(output / "peak_information.pdf", metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
