"""Independent numerical checks of CALIPSE's analytic example.

The integrals and atomic reconstruction provide a second route to the plotted
numbers. The output gives numerical evidence at the reported working precision.
"""

from pathlib import Path
import json

import mpmath as mp


HERE = Path(__file__).resolve().parents[1]


def rational(value):
    return mp.mpf(str(value))


def enclosed(value, interval):
    return rational(interval[0]) <= value <= rational(interval[1])


def target_read(t):
    # Substitute u=v² in the half-order relaxation-rate integral.
    return 1 - 2 / mp.pi * mp.quad(lambda v: mp.exp(-t * v**2) / (1 + v**2), [0, 1, mp.inf])


def atomic_rival(reads):
    # Derive the two nodes from a degree-two moment recurrence and recover
    # their amplitudes from the first two equations. No Schur inverse is used.
    increments = [right - left for left, right in zip([mp.mpf(0), *reads], reads)]
    m0, m1, m2, m3 = increments
    coefficients = mp.lu_solve(mp.matrix([[m0, m1], [m1, m2]]), mp.matrix([-m2, -m3]))
    nodes = mp.polyroots([1, coefficients[1], coefficients[0]], maxsteps=100)
    a0, a1 = mp.lu_solve(
        mp.matrix([[1 - x**j for x in nodes] for j in (1, 2)]), mp.matrix(reads[:2])
    )
    reconstructed = [sum(a * (1 - x**j) for a, x in zip((a0, a1), nodes)) for j in range(1, 5)]
    return nodes, (a0, a1), reconstructed


def uniform_area(lower, upper, threshold):
    return max(upper - max(lower, threshold), 0) / (upper - lower)


def gaussian_area(cutoff):
    return mp.quad(lambda x: mp.exp(-x**2 / 2) / mp.sqrt(2 * mp.pi), [cutoff, mp.inf])


def main():
    mp.mp.dps = 65
    family = json.loads((HERE / "family_certificate.json").read_text())
    checks = {}
    for case in family["cases"]:
        scale = rational(case["kappa"])
        reads = [target_read(scale**2 * j) for j in range(1, 5)]
        nodes, weights, reconstructed = atomic_rival(reads)
        assert all(0 < x < 1 for x in nodes)
        assert min(weights) > 0
        residual = max(abs(a - b) for a, b in zip(reads, reconstructed))
        assert residual < mp.mpf("1e-55")
        endpoint = 1 - sum(weights)
        assert enclosed(endpoint, case["endpoint_mass"])
        checks[case["kappa"]] = {
            "endpoint_mass": mp.nstr(endpoint, 24),
            "maximum_reading_residual": mp.nstr(residual, 8),
        }

    p0 = 1 - rational(checks["1"]["endpoint_mass"])
    alpha = mp.mpf("0.05")
    quantile = mp.findroot(lambda x: gaussian_area(x) - alpha, (1, 2))
    exact_powers = {}
    for sd_label, sign in (("0.085", 1), ("0.145", -1)):
        sd = rational(sd_label)
        b = mp.sqrt(3) * sd
        additive = uniform_area(1 - b, 1 + b, p0 + b * (1 - 2 * alpha))
        gaussian = gaussian_area(quantile - (1 - p0) / sd)
        assert sign * (gaussian - additive) > 0
        exact_powers[sd_label] = {"uniform": mp.nstr(additive, 16), "gaussian": mp.nstr(gaussian, 16)}

    z80 = mp.findroot(lambda x: gaussian_area(x) - mp.mpf("0.2"), (0.5, 1.0))
    at_eighty = (1 - p0) / (quantile + z80)
    precision = json.loads((HERE / "precision_budget_certificate.json").read_text())
    reference = next(case for case in precision["cases"] if case["kappa"] == "1")
    assert enclosed(100 * at_eighty, reference["threshold_sd_percent_of_target"]["gaussian-additive"])

    # A nearly flat mean can change the maximizing index under allowed errors.
    # This falsifies using the fifth observed value as the divisor in general.
    means = [mp.mpf("0.99999"), mp.mpf(1)]
    delta = mp.mpf("0.0001")
    perturbed = [means[0] * (1 + delta), means[1] * (1 - delta)]
    assert perturbed[0] > perturbed[1]
    normalised = [v / max(perturbed) for v in perturbed]
    assert max(abs(a - b) for a, b in zip(means, normalised)) <= 2 * delta / (1 - delta)

    print(json.dumps({
        "working_decimal_precision": mp.mp.dps,
        "reading_integral_and_atomic_reconstruction": checks,
        "additive_law_cross_checks": exact_powers,
        "gaussian_exact_trace_80_percent_sd": mp.nstr(100 * at_eighty, 18),
        "maximum_index_switch_example": {
            "mean": ["0.99999", "1"],
            "relative_error_half_width": "0.0001",
            "error_signs": [1, -1],
            "mean_peak_index_one_based": 2,
            "observed_peak_index_one_based": 1,
        },
    }, indent=2))


if __name__ == "__main__":
    main()
