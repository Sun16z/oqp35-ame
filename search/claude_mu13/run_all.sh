#!/bin/bash
# Re-runnable launcher: each run resumes from its last checkpoint (runs/*.npy + *.json).
cd "$(dirname "$0")"
export OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2
for cfg in "16 0" "16 1" "13 0" "13 1" "14 0"; do set -- $cfg
  ../.venv_agent/bin/python -I ap13.py runs/ap13_R$1_s$2 13 6 $1 $2 4000 >> runs/ap13_R$1_s$2.log 2>&1 &
done
wait
