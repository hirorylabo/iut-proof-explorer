#!/usr/bin/env bash
# Keep the documented shell entry point. The checker uses the Python 3 standard library.
set -eu
exec python3 "$(dirname "$0")/prior_art_check.py" "$@"
