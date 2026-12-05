#!/usr/bin/env python3
"""
Experiment B: Non-Stabilizer Cubic Phase States on Z_4^8 for AME(8, 4)

State family (3rd level of Clifford hierarchy over Z_4):
    |psi_f> = 4^{-4} sum_{z in Z_4^8} i^{f(z)} |z>
where
    f(z) = sum_{a<b<c} T_{abc} z_a z_b z_c  +  sum_{a!=b} M_{ab} z_a^2 z_b  +  sum_{a<b} Q_{ab} z_a z_b  (mod 4)
with T_{abc} in Z_4 (56), M_{ab} in Z_2 (56, since 2 z_a^2 z_b = 2 z_a z_b mod 4), Q_{ab} in Z_4 (28).

Protocol:
  1. Phase 1 (Quadratic / Stabilizer baseline): Find the 68/70 ceiling on Q_{ab} in Z_4.
  2. Phase 2 (Cubic warm-start + targeted SA): Start from the 68/70 state and turn on
     non-stabilizer cubic terms (T_{abc}, M_{ab}) to see if we can break 68/70 -> 69/70 or 70/70!
  3. Phase 3 (Cold-start Cubic SA + Z_8/Z_7 symmetric cubic scan): Search directly in the
     full 140-parameter cubic space and cyclic-symmetric subspaces.
"""

import time
import itertools
import numpy as np
import torch

N = 8
K = 4
D = 4
DIM = D ** N  # 65536
TARGET_PURITY = 1.0 / (D ** K)  # 1/256 = 0.00390625


def precompute_tables():
    """Precompute Z_4^8 coordinates, monomial basis tables, and all 70 cut permutations."""
    idx = np.arange(DIM, dtype=np.int32)
    z = np.empty((DIM, N), dtype=np.int8)
    tmp = idx.copy()
    for i in range(N):
        z[:, i] = tmp & 3
        tmp >>= 2

    # Monomial tables (mod 4)
    # 1. Quadratic pairs (28): z_a * z_b
    q_pairs = list(itertools.combinations(range(N), 2))
    Q_tab = np.empty((len(q_pairs), DIM), dtype=np.int8)
    for k, (a, b) in enumerate(q_pairs):
        Q_tab[k] = (z[:, a] * z[:, b]) & 3

    # 2. Mixed cubic pairs (56): z_a^2 * z_b (only coeff in {0, 1} matters modulo Q_tab)
    m_pairs = [(a, b) for a in range(N) for b in range(N) if a != b]
    M_tab = np.empty((len(m_pairs), DIM), dtype=np.int8)
    for k, (a, b) in enumerate(m_pairs):
        M_tab[k] = (z[:, a] * z[:, a] * z[:, b]) & 3

    # 3. Trilinear cubic triples (56): z_a * z_b * z_c
    t_triples = list(itertools.combinations(range(N), 3))
    T_tab = np.empty((len(t_triples), DIM), dtype=np.int8)
    for k, (a, b, c) in enumerate(t_triples):
        T_tab[k] = (z[:, a] * z[:, b] * z[:, c]) & 3

    # 4. All 70 4|4 cuts: precompute gather indices mapping flat 0..65535 -> (256, 256)
    cuts = list(itertools.combinations(range(N), K))
    assert len(cuts) == 70
    pow4 = np.array([1, 4, 16, 64], dtype=np.int32)
    cut_perms = np.empty((70, DIM), dtype=np.int64)
    for c_idx, A in enumerate(cuts):
        B = [i for i in range(N) if i not in A]
        a_val = (z[:, list(A)].astype(np.int32) * pow4).sum(axis=1)
        b_val = (z[:, B].astype(np.int32) * pow4).sum(axis=1)
        inv_p = np.empty(DIM, dtype=np.int64)
        inv_p[a_val * 256 + b_val] = idx
        cut_perms[c_idx] = inv_p

    return q_pairs, m_pairs, t_triples, Q_tab, M_tab, T_tab, cuts, cut_perms


PHASE_LUT = torch.tensor([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=torch.complex64) / 256.0


def eval_all_70_cuts(f_mod4, cut_perms_t):
    """
    Evaluate Tr(rho_A^2) - 1/256 for all 70 cuts using batched PyTorch complex64 GEMM.
    Returns (total_excess, n_perfect, excesses_np).
    """
    psi = PHASE_LUT[torch.from_numpy(f_mod4).long()]  # (65536,) complex64
    # Gather all 70 cuts at once: (70, 256, 256)
    M = psi[cut_perms_t].view(70, 256, 256)
    # Batched rho_A = M @ M^H -> (70, 256, 256)
    rho = torch.bmm(M, M.conj().transpose(1, 2))
    purities = torch.sum(rho.real * rho.real + rho.imag * rho.imag, dim=(1, 2))
    excess = (purities - TARGET_PURITY).numpy()
    excess = np.maximum(excess, 0.0)
    n_perfect = int(np.sum(excess < 1e-6))
    return float(np.sum(excess)), n_perfect, excess


def run_sa(
    Q_tab, M_tab, T_tab, cut_perms_t,
    q_init=None, m_init=None, t_init=None,
    allow_cubic=True, steps=1500, t_start=0.05, t_end=1e-4, seed=0, label=""
):
    rng = np.random.default_rng(seed)
    nQ, nM, nT = Q_tab.shape[0], M_tab.shape[0], T_tab.shape[0]
    q = np.zeros(nQ, dtype=np.int8) if q_init is None else q_init.copy()
    m = np.zeros(nM, dtype=np.int8) if m_init is None else m_init.copy()
    t = np.zeros(nT, dtype=np.int8) if t_init is None else t_init.copy()

    f = ((q @ Q_tab) + (m @ M_tab) + (t @ T_tab)) & 3
    cur_E, cur_perf, cur_exc = eval_all_70_cuts(f, cut_perms_t)

    best_E, best_perf = cur_E, cur_perf
    best_q, best_m, best_t = q.copy(), m.copy(), t.copy()
    best_exc = cur_exc.copy()

    t0 = time.time()
    for step in range(steps):
        temp = t_start * ((t_end / t_start) ** (step / max(steps - 1, 1)))

        # Propose 1-coordinate (or occasionally 2-coordinate) move
        if not allow_cubic:
            kind = 0
        else:
            r = rng.random()
            if r < 0.30:
                kind = 0  # Q
            elif r < 0.65:
                kind = 1  # M
            else:
                kind = 2  # T

        if kind == 0:
            idx = int(rng.integers(nQ))
            delta = int(rng.integers(1, 4))
            old_val = q[idx]
            new_val = (old_val + delta) & 3
            f_new = (f + delta * Q_tab[idx]) & 3
        elif kind == 1:
            idx = int(rng.integers(nM))
            old_val = m[idx]
            new_val = 1 - old_val
            delta = (new_val - old_val) & 3
            f_new = (f + delta * M_tab[idx]) & 3
        else:
            idx = int(rng.integers(nT))
            delta = int(rng.integers(1, 4))
            old_val = t[idx]
            new_val = (old_val + delta) & 3
            f_new = (f + delta * T_tab[idx]) & 3

        new_E, new_perf, new_exc = eval_all_70_cuts(f_new, cut_perms_t)
        dE = new_E - cur_E
        if dE <= 0 or rng.random() < np.exp(-dE / max(temp, 1e-12)):
            f = f_new
            cur_E, cur_perf, cur_exc = new_E, new_perf, new_exc
            if kind == 0:
                q[idx] = new_val
            elif kind == 1:
                m[idx] = new_val
            else:
                t[idx] = new_val

            if (cur_perf > best_perf) or (cur_perf == best_perf and cur_E < best_E):
                best_E, best_perf = cur_E, cur_perf
                best_q, best_m, best_t = q.copy(), m.copy(), t.copy()
                best_exc = cur_exc.copy()
                if best_perf == 70:
                    print(f"[{label}] JACKPOT! 70/70 AME(8,4) FOUND at step {step}!")
                    break

    dt = time.time() - t0
    print(
        f"[{label:24s}] best_perf = {best_perf:2d}/70 | best_E = {best_E:.6f} "
        f"| nnz(Q,M,T)=({np.count_nonzero(best_q)},{np.count_nonzero(best_m)},{np.count_nonzero(best_t)}) | {dt:.1f}s"
    )
    return best_E, best_perf, best_q, best_m, best_t, best_exc


def main():
    t0 = time.time()
    q_pairs, m_pairs, t_triples, Q_tab, M_tab, T_tab, cuts, cut_perms = precompute_tables()
    cut_perms_t = torch.from_numpy(cut_perms)
    print(f"Precomputed Z_4^8 tables (dim={DIM}, 70 cuts, 28 Q + 56 M + 56 T) in {time.time() - t0:.2f}s\n")

    print("=" * 72)
    print("PHASE 1: Quadratic Z_4 Stabilizer Baseline (reproducing 68/70 ceiling)")
    print("=" * 72)
    best_quad = None
    for seed in range(4):
        rng = np.random.default_rng(1000 + seed)
        q0 = rng.integers(0, 4, size=len(q_pairs), dtype=np.int8)
        res = run_sa(
            Q_tab, M_tab, T_tab, cut_perms_t,
            q_init=q0, allow_cubic=False, steps=400, t_start=0.05, t_end=1e-4,
            seed=1000 + seed, label=f"Quad-SA seed={seed}"
        )
        if best_quad is None or res[1] > best_quad[1] or (res[1] == best_quad[1] and res[0] < best_quad[0]):
            best_quad = res

    print("\n" + "=" * 72)
    print("PHASE 2: Warm-Start Cubic SA from Best Quadratic State (breaking 68/70?)")
    print("=" * 72)
    _, q_perf, q_best, _, _, q_exc = best_quad
    bad_cuts = [cuts[i] for i in range(70) if q_exc[i] >= 1e-6]
    print(f"Starting from quadratic state with {q_perf}/70 perfect cuts (bad cuts: {bad_cuts[:6]})")
    for seed in range(6):
        run_sa(
            Q_tab, M_tab, T_tab, cut_perms_t,
            q_init=q_best, allow_cubic=True, steps=800, t_start=0.03, t_end=1e-4,
            seed=2000 + seed, label=f"WarmCubic seed={seed}"
        )

    print("\n" + "=" * 72)
    print("PHASE 3: Cold-Start Full Cubic Z_4^8 SA (random Q, M, T)")
    print("=" * 72)
    for seed in range(6):
        rng = np.random.default_rng(3000 + seed)
        q0 = rng.integers(0, 4, size=len(q_pairs), dtype=np.int8)
        m0 = rng.integers(0, 2, size=len(m_pairs), dtype=np.int8)
        t0_c = rng.integers(0, 4, size=len(t_triples), dtype=np.int8)
        run_sa(
            Q_tab, M_tab, T_tab, cut_perms_t,
            q_init=q0, m_init=m0, t_init=t0_c, allow_cubic=True, steps=800,
            t_start=0.08, t_end=1e-4, seed=3000 + seed, label=f"ColdCubic seed={seed}"
        )


if __name__ == "__main__":
    main()
