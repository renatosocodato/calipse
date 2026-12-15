"""Reproduce the numeric certificates and figures from an extracted CALIPSE archive."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(script, capture=False):
    return subprocess.run([sys.executable, "-B", script], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def main():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch for {name}")
    inputs = json.loads(run("intervals/moment_intervals.py", True))
    saved = json.loads((ROOT / "four_moment_intervals.json").read_text())
    if inputs["moment_intervals"][:len(saved["moment_intervals"])] != saved["moment_intervals"]:
        raise ValueError("Moment bounds do not match")
    for item in ("calibration", "family", "additive_calibration", "five_readings",
                 "trace_sensitivity", "precision_budget", "calibration_readouts"):
        script = f"certify_{item}.py"
        result = item.removesuffix("s") + "_certificate.json"
        if item == "calibration_readouts":
            script, result = "verify_calibration_readouts.py", "calibration_curve_readouts.json"
        if json.loads(run(script, True)) != json.loads((ROOT / result).read_text()):
            raise ValueError(f"Results differ in {result}")
        print("Reproduced", result)
    run("verify_reference.py")
    for figure in ("peak_information", "calibration_power", "design_limits"):
        run(f"plot_{figure}.py")


if __name__ == "__main__":
    main()
