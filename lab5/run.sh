#!/usr/bin/env bash
set -euo pipefail
mkdir -p results
NuSMV model.smv 2>&1 | tee results/nusmv.log
