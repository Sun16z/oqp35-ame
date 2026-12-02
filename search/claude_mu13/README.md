# μ₁₃ search notes (2026-12-02)

Question (Pandya, arXiv:2611.17216): is there a 6-uniform 13-qubit mixed state of rank 9–13 (μ₁₃ ≤ 13)?
Known: 9 ≤ μ₁₃ ≤ 16. Motivation was AME(13,26) via Thm II.6, but Pandya's arXiv:2612.00509 (30 Nov 2026, §IV.4)
already claims an AME(13,26) state by a different (mixed-phase, Hermite-interpolation) construction, so this search was stopped.

## Results

1. **CWS-diagonal family, graph `D5_ADJ_ROWS` (rigorous).** For ρ = Σ_c p_c Z^c|G⟩⟨G|Z^c, 6-uniformity ⇔ Walsh(p) vanishes on the
   195 x with wt(g_x) ≤ 6, and rank = |supp p|. An exact integer-checked dual certificate (`cws_d5_certificate.json`,
   y₀ = 972421/10⁷) gives max_c p_c ≤ y₀, hence **rank ≥ 11** for this graph. Ranks 11–13 on this graph are not excluded.
   Reproduce: `../.venv_agent/bin/python -I cws_cert.py out.json`.
2. **Gradient search (Gemini's `ame13_rank13_probe.py` approach) fails calibration.** From a random start, L-BFGS on the cut-purity
   loss at R = 16 (where solutions are known to exist) stalled at loss 0.120, max per-cut Frobenius error 9.0e-3. Its R = 13
   "plateaus" are therefore not evidence.
3. **Alternating projections (`ap13.py`).** Exact projection onto {Tr(Eρ)=0, 1 ≤ wt(E) ≤ 6} in the Pauli basis, alternated with
   rank-R truncation. Recovers known small cases (AME(5,2), AME(6,2) to ~1e-11; N=7, K=3, R=2 to ~1e-7, slowly).
   At N = 13 (≈9.5 s/iteration with 5 runs in parallel) runs were stopped at iteration 340, all still slowly decreasing,
   with no separation between ranks:

   | run | distance to 6-uniform set at it 340 |
   |---|---|
   | R=16 seed 0 / 1 | 3.74e-3 / 3.73e-3 |
   | R=14 seed 0 | 3.47e-3 |
   | R=13 seed 0 / 1 | 3.33e-3 / 3.33e-3 |

   Inconclusive. Logs and convergence histories in `runs/*.log`, `runs/*.json`; the `.npy` state checkpoints
   (needed to resume with `run_all.sh`) are not committed.
