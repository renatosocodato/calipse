"""Recompute the four- and five-reading claims in Figure 1 from rational enclosures."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

if Path(__file__).with_name("reference_trace.py").is_file():
    from reference_trace import step_box
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from certify_family import step_box

from certify_calibration import ALPHA, DELTA, bounds


def hankel_minors(ratios):
    d0, d1, d2, d3, d4 = (b - a for a, b in zip(ratios, ratios[1:]))
    second = d0 * d2 - d1**2
    third = d0 * (d2 * d4 - d3**2) - d1 * (d1 * d4 - d2 * d3) + d2 * (d1 * d3 - d2**2)
    return d0, second, third


def main():
    reads = step_box(Fraction(1), count=5)
    four = reads[:4]
    p_lower, p_upper = bounds(four)
    factor = (1 + DELTA) / (1 - DELTA)
    _, p_cap = bounds([(lo / factor, hi * factor) for lo, hi in four])
    reported_cap = Fraction("0.81189362")
    half_width = Fraction("0.25")
    offset = (1 - 2 * ALPHA) * half_width
    cutoff = reported_cap + offset
    lower_power = (1 + half_width - cutoff) / (2 * half_width)
    upper_power = ALPHA + (1 - p_lower) / (2 * half_width)
    if not (p_cap <= reported_cap and Fraction("0.4262") <= lower_power
            <= upper_power <= Fraction("0.4349")):
        raise ValueError("The four-reading calculations do not support the displayed power bounds.")

    if not (2 * (reported_cap - p_lower) <= ALPHA / factor
            and Fraction("0.43485") < ALPHA + 2 * (1 - p_upper)
            and upper_power < Fraction("0.43495")):
        raise ValueError("The uniform-window hypotheses do not support attained power of 43.49%.")

    delta_five = Fraction("0.00011875549")
    # Two noisy records can differ from their own normalized means by one radius each.
    radius = 4 * delta_five / (1 - delta_five)
    last_low, last_high = reads[-1]
    ratio_box = [(lo / last_high - radius, hi / last_low + radius) for lo, hi in reads[:-1]]
    # The Hankel matrix is affine in these ratios, so positive definiteness at
    # every corner certifies positive definiteness throughout the box.
    all_minors = [hankel_minors((0, *corner, 1)) for corner in product(*ratio_box)]
    floors = (Fraction("0.7451"), Fraction("0.03232"), Fraction("6.57e-12"))
    for column, floor in zip(zip(*all_minors), floors, strict=True):
        if min(column) <= floor:
            raise ValueError("The Hankel minor bounds in Section S1.3 failed verification.")

    print(f"Support-based fixed window: cutoff {float(cutoff):.8f} A, "
          f"target power {float(lower_power):.8f}.")
    print(f"Observed box: cutoff S(Y) + 0.9 b (here b = {float(half_width):.2f} A), "
          f"target power at least {float(lower_power):.8f} by box inclusion.")
    print(f"Prespecified target, uniform errors: cutoff P0 + {float(offset):.3f} A "
          f"(approximately {float((p_lower + p_upper) / 2 + offset):.8f} A).")
    print("The window condition holds. Optimal power rounds to 43.49%.")
    print("Five readings: the three minor bounds hold at all 16 corners at half-width 0.011875549%.")


if __name__ == "__main__":
    main()
