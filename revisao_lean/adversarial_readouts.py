"""Independent finite checks for the CALIPSE proof-to-manuscript review."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]


def spectra_ratios():
    widths = [Q(0), Q(1, 10000), Q(1, 10), Q(9, 10)]
    means = [(Q(0), Q(1), Q(1)), (Q(1), Q(99999, 100000), Q(1, 2))]
    boxes = 0
    switches = 0
    for width, means_row, signs in product(widths, means, product([-1, 0, 1], repeat=3)):
        trace = [mean * (1 + width * sign) for mean, sign in zip(means_row, signs)]
        largest = max(trace)
        reference = max(means_row)
        switches += trace.index(largest) != means_row.index(reference)
        for before, after in zip(means_row, trace):
            assert after / (1 + width) <= before <= after / (1 - width)
            assert abs(before / reference - after / largest) <= 2 * width / (1 - width)
            assert after / largest == (after * Q(17, 3)) / (largest * Q(17, 3))
            boxes += 1
    assert switches > 0
    return {"trace_coordinates_checked": boxes, "peak_index_switches": switches}


def spectral_rank():
    nodes = [Q(0), Q(1, 4), Q(3, 4), Q(1)]
    weights = [Q(0), Q(1, 3), Q(2, 3)]
    degenerate = 0
    identifiable = 0
    for a, b, x, y in product(weights, weights, nodes, nodes):
        readings = [a * (1 - x**j) + b * (1 - y**j) for j in range(5)]
        d = [v - u for u, v in zip(readings, readings[1:])]
        k, l, m = d[0] - d[1], d[1] - d[2], d[2] - d[3]
        det = k * m - l**2
        assert det == a * b * ((1 - x) * (1 - y) * (x - y))**2
        if det:
            assert (m * d[0]**2 - 2 * l * d[0] * d[1] + k * d[1]**2) / det == a + b
            identifiable += 1
        else:
            degenerate += 1
    return {"rank_deficient_cases": degenerate, "plateaus_recovered": identifiable}


def clipped_lengths():
    widths = [Q(1, 100), Q(1, 4), Q(3, 4)]
    alpha = [Q(1, 20), Q(1, 2), Q(19, 20)]
    center = [Q(1, 8), Q(4, 5), Q(1)]
    count, separated = 0, 0
    for b, p, a, relative in product(widths, center, alpha, (False, True)):
        radius = b * p if relative else b
        c = p + radius * (1 - 2 * a)
        above = (1 + b - max(1 - b, c)) / (2 * b)
        direct = max(Q(0), above)
        formula = a + (1 - p) / (2 * b)
        if relative:
            formula += (1 - p) * (Q(1, 2) - a)
        assert direct == min(Q(1), formula)
        assert max(Q(0), ((p + radius) - max(p - radius, c)) / (2 * radius)) == a
        separated += c < 1 - b
        count += 1
    mp.mp.dps = 65
    pdf = lambda x: mp.exp(-x*x/2) / mp.sqrt(2*mp.pi)
    z = mp.sqrt(2)*mp.erfinv(mp.mpf("0.9"))
    assert abs(mp.quad(pdf, [z, mp.inf]) - mp.mpf("0.05")) < mp.mpf("1e-63")
    return {"uniform_support_cases": count, "cut_below_target_support": separated,
            "gaussian_alpha_by_quadrature": str(mp.quad(pdf, [z, mp.inf]))}


def trace_cap_threshold():
    mp.mp.dps = 65
    f = [1 - mp.exp(i)*mp.erfc(mp.sqrt(i)) for i in range(1, 5)]
    def maximum(delta):
        r = (1 + delta) / (1 - delta)
        caps = []
        for bits in product([False, True], repeat=4):
            y = [v*r if bit else v/r for v, bit in zip(f, bits)]
            v, w = y[0], y[1]-y[0]
            a, b, c = 2*y[0]-y[1], 2*y[1]-y[0]-y[2], 2*y[2]-y[1]-y[3]
            det = a*c-b*b
            assert a > 0 and det > 0
            caps.append((c*v*v-2*b*v*w+a*w*w)/det)
        return max(caps)
    doc = json.loads((ROOT / "trace_sensitivity_certificate.json").read_text())
    dl, dr = map(mp.mpf, doc["range_where_this_certificate_ceases_to_prove_strict_gain"])
    left, right = maximum(dl), maximum(dr)
    assert left < 1 < right
    tight = maximum(mp.mpf("0.001"))
    assert 2*(1-tight) > mp.mpf("0.2162")
    family = json.loads((ROOT / "family_certificate.json").read_text())
    alpha = mp.mpf("0.05")
    z = mp.sqrt(2) * mp.erfinv(1 - 2*alpha)
    root_three = mp.sqrt(3)

    def powers(s, gap):
        value = alpha + gap/(2*root_three*s)
        return (min(1, value + gap*(mp.mpf("0.5") - alpha)),
                min(1, value), (1 + mp.erf((gap/s-z)/mp.sqrt(2)))/2)

    widest = (mp.mpf(0), "", "", "")
    labels = ["relative uniform", "additive uniform", "additive Gaussian"]
    for row in family["cases"]:
        upper_gap = mp.mpf(row["endpoint_mass"][1])
        lower_gap = 1 - mp.mpf(row["largest_enclosed_null_plateau"])
        for j in range(1, 351):
            s = mp.mpf(j)/1000
            bounds = zip(powers(s, lower_gap), powers(s, upper_gap), labels)
            widest = max(widest, *((hi-lo, row["kappa"], label, str(s))
                                   for lo, hi, label in bounds))
    assert widest[0] < mp.mpf("0.035")
    return {"low_side_cap": str(left), "high_side_cap": str(right),
            "guaranteed_gain_at_trace_error_0.001": str(2*(1-tight)),
            "widest_plotted_band": {"width_percentage_points": str(100*widest[0]),
                                    "kappa": widest[1], "law": widest[2],
                                    "target_sd_over_plateau": widest[3]}}



def main():
    checks = {"1": spectra_ratios, "2": spectral_rank, "3": clipped_lengths,
              "4": trace_cap_threshold}
    print(json.dumps(checks[sys.argv[1]](), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
