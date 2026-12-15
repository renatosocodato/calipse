#!/bin/sh
# Use the journal sources for the submission files and the private reading copy.
set -eu
cd "$(dirname "$0")"
exec python3 -B technometrics/build_submission.py
