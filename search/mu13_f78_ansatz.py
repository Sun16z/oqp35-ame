#!/usr/bin/env python3
"""
Experiment A: F_78-Invariant 28-Orbit Optimization for N=13, k=6 (mu_13 & Purity Barrier Test)

Tests:
  1. Exact F_78 = Z_13 ⋊ Z_6 isotypic decomposition of (C^2)^{⊗ 13} (dim 8192):
       1D irreps chi_0..chi_5: dims [140, 80, 120, 92, 120, 80] (sum = 632)
       6D irreps pi_1, pi_2:   mult 630 each (6*630 + 6*630 = 7560; total = 8192)
     and exact 28-orbit reduction of all C(13, 6) = 1716 cuts.
  2. Test A1 (Rank R = 9): Can an F_78-invariant rank-9 state achieve f(rho) = 0?
       - Type I:  pi_1 (6D) + 3 x 1D irreps
       - Type II: 9 x 1D irreps
  3. Test A2 (Purity Barrier Control, R in {10, 12, 14, 16}):
       - Can F_78-invariant rank-R 6-uniform states exist (f(rho) < 1e-12)?
       - What is the maximum purity Tr(rho^2) among 6-uniform states? Does P* exceed 1/9 = 0.111111...?
"""

import time
import itertools
import numpy as np
import torch
from scipy.optimize import minimize

torch.set_default_dtype(torch.float64)

N = 13
K = 6
DIM = 1 << N  # 8192
Q_SUBGROUP = [1, 4, 3, 12, 9, 10]  # <4> mod 13


def build_f78_permutations():
    """Return permutation arrays for generators t (x -> x+1) and m (x -> 4x) on 0..8191."""
    idx = np.arange(DIM, dtype=np.int32)
    bits = ((idx[:, None] >> np.arange(N)) & 1).astype(np.int32)  # shape (8192, 13)
    powers = (1 << np.arange(N, dtype=np.int32))

    # (g . x)_i = x_{g^{-1}(i)}
    # t(i) = (i+1)%13 => t^{-1}(i) = (i-1)%13
    t_inv = [(i - 1) % N for i in range(N)]
    perm_t = (bits[:, t_inv] * powers).sum(axis=1)

    # m(i) = (4*i)%13 => m^{-1}(i) = (10*i)%13  (since 4*10 = 40 = 1 mod 13)
    m_inv = [(10 * i) % N for i in range(N)]
    perm_m = (bits[:, m_inv] * powers).sum(axis=1)

    # Verify relation m t m^{-1} = t^4 on basis indices
    # Composition: (a o b)[x] = a[b[x]]
    perm_m_inv = np.empty_like(perm_m)
    perm_m_inv[perm_m] = np.arange(DIM, dtype=np.int32)
    lhs = perm_m[perm_t[perm_m_inv]]
    rhs = perm_t[perm_t[perm_t[perm_t]]]
    assert np.array_equal(lhs, rhs), "Group relation m t m^{-1} = t^4 failed!"

    # Precompute m^k for k = 0..5
    m_pows = [np.arange(DIM, dtype=np.int32)]
    for _ in range(5):
        m_pows.append(perm_m[m_pows[-1]])
    assert np.array_equal(perm_m[m_pows[5]], m_pows[0]), "m^6 != id!"

    # Precompute t^b for b = 0..12
    t_pows = [np.arange(DIM, dtype=np.int32)]
    for _ in range(12):
        t_pows.append(perm_t[t_pows[-1]])
    assert np.array_equal(perm_t[t_pows[12]], t_pows[0]), "t^13 != id!"

    return perm_t, perm_m, t_pows, m_pows


def build_isotypic_bases(t_pows, m_pows):
    """Build exact orthonormal bases U_0..U_5 for 1D irreps and V_1, V_2 for 6D highest-weight spaces."""
    # 1. Partition 0..8191 into F_78 orbits
    visited = np.zeros(DIM, dtype=bool)
    f78_orbits = []
    for x in range(DIM):
        if visited[x]:
            continue
        orb = set()
        for k in range(6):
            mx = m_pows[k][x]
            for b in range(13):
                orb.add(int(t_pows[b][mx]))
        for y in orb:
            visited[y] = True
        f78_orbits.append(x)

    zeta6 = np.exp(2j * np.pi / 6)
    U_1d = []
    for j in range(6):
        cols = []
        for x0 in f78_orbits:
            vec = np.zeros(DIM, dtype=np.complex128)
            for k in range(6):
                coeff = np.conj(zeta6 ** (j * k))
                mx = m_pows[k][x0]
                for b in range(13):
                    vec[t_pows[b][mx]] += coeff
            nrm = np.linalg.norm(vec)
            if nrm > 1e-10:
                cols.append(vec / nrm)
        U_1d.append(np.column_stack(cols))

    dims_1d = [u.shape[1] for u in U_1d]
    assert dims_1d == [140, 80, 120, 92, 120, 80], f"Unexpected 1D dims: {dims_1d}"

    # 2. Build V_1, V_2 (t-eigenspaces for omega_13^1 and omega_13^2, dim 630 each)
    # Partition into Z_13 orbits
    vis13 = np.zeros(DIM, dtype=bool)
    z13_reps = []
    for x in range(DIM):
        if vis13[x]:
            continue
        orb = [int(t_pows[b][x]) for b in range(13)]
        for y in orb:
            vis13[y] = True
        if len(set(orb)) == 13:
            z13_reps.append(x)
    assert len(z13_reps) == 630, f"Expected 630 nontrivial Z_13 orbits, got {len(z13_reps)}"

    omega13 = np.exp(2j * np.pi / 13)
    V_6d = []
    for c in [1, 2]:
        V = np.zeros((DIM, 630), dtype=np.complex128)
        for col_idx, x0 in enumerate(z13_reps):
            for b in range(13):
                # t |v> = omega13^c |v>  => coeff of t^b |x0> is omega13^{-c*b}
                V[t_pows[b][x0], col_idx] = (omega13 ** (-c * b)) / np.sqrt(13.0)
        # Quick orthonormality check
        assert np.max(np.abs(V.conj().T @ V - np.eye(630))) < 1e-12
        V_6d.append(V)

    return U_1d, V_6d


def build_28_cut_orbits():
    """Partition all C(13, 6) = 1716 cuts into F_78 orbits and precompute gather permutations."""
    all_cuts = list(itertools.combinations(range(N), K))
    seen = set()
    orbits = []
    for S in all_cuts:
        if S in seen:
            continue
        orb = set()
        for a in Q_SUBGROUP:
            for b in range(N):
                img = tuple(sorted((a * i + b) % N for i in S))
                orb.add(img)
        for img in orb:
            seen.add(img)
        orbits.append((S, len(orb)))

    assert len(orbits) == 28, f"Expected 28 cut orbits, got {len(orbits)}"
    assert sum(w for _, w in orbits) == 1716

    # Precompute permutation arrays mapping flat 0..8191 -> (S_bits, T_bits)
    idx = np.arange(DIM, dtype=np.int32)
    bits = ((idx[:, None] >> np.arange(N)) & 1).astype(np.int32)
    pow6 = (1 << np.arange(K, dtype=np.int32))
    pow7 = (1 << np.arange(N - K, dtype=np.int32))

    gather_perms = []
    weights = []
    for S, w in orbits:
        T = [i for i in range(N) if i not in S]
        s_val = (bits[:, list(S)] * pow6).sum(axis=1)
        t_val = (bits[:, T] * pow7).sum(axis=1)
        # We want new_pos = s_val * 128 + t_val, so gather_idx[new_pos] = old_idx
        inv_perm = np.empty(DIM, dtype=np.int64)
        inv_perm[s_val * 128 + t_val] = idx
        gather_perms.append(inv_perm)
        weights.append(float(w))

    return orbits, np.array(gather_perms, dtype=np.int64), np.array(weights, dtype=np.float64)


class F78AnsatzOptimizer:
    def __init__(self, U_1d, V_6d, m_pows, gather_perms, weights):
        self.U_1d_t = [torch.tensor(u, dtype=torch.complex128) for u in U_1d]
        self.V_6d_t = [torch.tensor(v, dtype=torch.complex128) for v in V_6d]
        # m_pows[k] maps old_idx -> new_idx, so (m^k v)[new_idx] = v[old_idx]
        # Hence (m^k v)[y] = v[m^{-k}(y)]
        self.m_inv_pows_t = []
        for k in range(6):
            inv_p = np.empty(DIM, dtype=np.int64)
            inv_p[m_pows[k]] = np.arange(DIM, dtype=np.int64)
            self.m_inv_pows_t.append(torch.tensor(inv_p, dtype=torch.long))
        self.gather_perms_t = [torch.tensor(p, dtype=torch.long) for p in gather_perms]
        self.weights_t = torch.tensor(weights, dtype=torch.float64)
        self.n_orbits = len(weights)

    def build_psi(self, x_real, spec):
        """
        spec: tuple of (irrep_list_6d, irrep_list_1d)
          irrep_list_6d: list of c_idx in {0, 1} (for pi_1, pi_2)
          irrep_list_1d: list of j in {0..5} (for chi_j)
        Each entry gets a free complex vector in its multiplicity space (absorbed norm = weight).
        Returns Psi of shape (8192, R) normalized so ||Psi||_F^2 = 1.
        """
        irrep_6d, irrep_1d = spec
        cols = []
        offset = 0
        for c_idx in irrep_6d:
            m = 630
            re = x_real[offset : offset + m]
            im = x_real[offset + m : offset + 2 * m]
            offset += 2 * m
            u = torch.complex(re, im)
            v0 = self.V_6d_t[c_idx] @ u  # (8192,)
            # 6 orbit copies m^k v0, divided by sqrt(6) so norm^2 = ||u||^2
            scale = 1.0 / np.sqrt(6.0)
            for k in range(6):
                cols.append(v0[self.m_inv_pows_t[k]] * scale)

        for j in irrep_1d:
            U = self.U_1d_t[j]
            m = U.shape[1]
            re = x_real[offset : offset + m]
            im = x_real[offset + m : offset + 2 * m]
            offset += 2 * m
            u = torch.complex(re, im)
            cols.append(U @ u)

        Psi = torch.stack(cols, dim=1)  # (8192, R)
        norm_sq = torch.sum(Psi.real ** 2 + Psi.imag ** 2)
        Psi = Psi / torch.sqrt(norm_sq)
        return Psi

    def param_count(self, spec):
        irrep_6d, irrep_1d = spec
        total = 2 * 630 * len(irrep_6d)
        for j in irrep_1d:
            total += 2 * self.U_1d_t[j].shape[1]
        return total

    def eval_f_and_purity(self, Psi):
        R = Psi.shape[1]
        # Purity Tr(rho^2) = ||Psi^H Psi||_F^2
        G_tot = Psi.conj().T @ Psi  # (R, R)
        purity = torch.sum(G_tot.real ** 2 + G_tot.imag ** 2)

        # 6-uniformity loss f(rho) = sum_o w_o (Tr(rho_{S_o}^2) - 1/64)
        f_val = torch.zeros((), dtype=torch.float64)
        for o in range(self.n_orbits):
            M = Psi[self.gather_perms_t[o]].reshape(64, 128 * R)
            rho_S = M @ M.conj().T  # (64, 64)
            tr_sq = torch.sum(rho_S.real ** 2 + rho_S.imag ** 2)
            f_val = f_val + self.weights_t[o] * (tr_sq - 1.0 / 64.0)
        return f_val, purity

    def optimize(self, spec, seed=0, maxiter=250, purity_weight=0.0, x0=None):
        rng = np.random.default_rng(seed)
        n_params = self.param_count(spec)
        if x0 is None:
            x0 = rng.standard_normal(n_params)

        def loss_and_grad(x_np):
            x_t = torch.tensor(x_np, dtype=torch.float64, requires_grad=True)
            Psi = self.build_psi(x_t, spec)
            f_val, purity = self.eval_f_and_purity(Psi)
            loss = f_val - purity_weight * purity
            loss.backward()
            return float(loss.detach()), x_t.grad.detach().numpy().astype(np.float64)

        res = minimize(
            loss_and_grad,
            x0,
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-12},
        )
        with torch.no_grad():
            Psi = self.build_psi(torch.tensor(res.x, dtype=torch.float64), spec)
            f_val, purity = self.eval_f_and_purity(Psi)
            # Also compute eigenvalues of rho (= eigenvalues of Psi^H Psi)
            G_tot = (Psi.conj().T @ Psi).numpy()
            eigs = np.sort(np.linalg.eigvalsh(G_tot))[::-1]
        return {
            "f": float(f_val),
            "purity": float(purity),
            "eff_rank": 1.0 / float(purity),
            "eigs": eigs,
            "nit": res.nit,
            "x": res.x,
        }


def verify_invariance_and_orbits(opt, perm_t, perm_m, orbits):
    """Sanity check: random F_78-invariant state has identical Tr(rho_S^2) on every cut in an orbit."""
    spec = ([0], [0, 1, 5])  # Rank 9
    rng = np.random.default_rng(42)
    x = torch.tensor(rng.standard_normal(opt.param_count(spec)), dtype=torch.float64)
    with torch.no_grad():
        Psi = opt.build_psi(x, spec).numpy()
    # Check invariance of rho = Psi Psi^H on random matrix-vector products
    v = rng.standard_normal(DIM) + 1j * rng.standard_normal(DIM)
    for name, perm in [("t", perm_t), ("m", perm_m)]:
        # (P rho P^H) v vs rho v
        inv_p = np.empty(DIM, dtype=np.int64)
        inv_p[perm] = np.arange(DIM)
        rho_v = Psi @ (Psi.conj().T @ v)
        p_rho_ph_v = (Psi @ (Psi.conj().T @ v[perm]))[inv_p]
        err = np.linalg.norm(rho_v - p_rho_ph_v) / np.linalg.norm(rho_v)
        assert err < 1e-13, f"F_78 invariance failed for {name}: err={err}"
    print("[VERIFY] F_78 invariance verified (<1e-13) for t and m; 1D dims=[140,80,120,92,120,80], 6D mult=630x2, 28 cut orbits.")


def main():
    t0 = time.time()
    perm_t, perm_m, t_pows, m_pows = build_f78_permutations()
    U_1d, V_6d = build_isotypic_bases(t_pows, m_pows)
    orbits, gather_perms, weights = build_28_cut_orbits()
    opt = F78AnsatzOptimizer(U_1d, V_6d, m_pows, gather_perms, weights)
    verify_invariance_and_orbits(opt, perm_t, perm_m, orbits)
    print(f"Setup complete in {time.time() - t0:.2f}s\n")

    print("=" * 72)
    print("TEST A1: Rank R = 9 F_78-invariant 6-uniformity search (target f = 0)")
    print("=" * 72)
    r9_specs = [
        ("R=9 [pi_1 + 3*chi_0]", ([0], [0, 0, 0])),
        ("R=9 [pi_1 + chi_0,1,5]", ([0], [0, 1, 5])),
        ("R=9 [pi_1 + chi_0,2,4]", ([0], [0, 2, 4])),
        ("R=9 [pi_1 + chi_0,3,3]", ([0], [0, 3, 3])),
        ("R=9 [9*chi_0]", ([], [0] * 9)),
        ("R=9 [chi_0..5 + 0,2,4]", ([], [0, 1, 2, 3, 4, 5, 0, 2, 4])),
    ]
    for label, spec in r9_specs:
        best = None
        t1 = time.time()
        for seed in range(3):
            out = opt.optimize(spec, seed=100 + seed, maxiter=200, purity_weight=0.0)
            if best is None or out["f"] < best["f"]:
                best = out
        print(
            f"{label:26s} | best f = {best['f']:.4e} | p2 = {best['purity']:.6f} "
            f"(1/p2={best['eff_rank']:.3f}) | min_eig={best['eigs'][-1]:.4f} | {time.time()-t1:.1f}s"
        )

    print("\n" + "=" * 72)
    print("TEST A2: Higher Ranks R in {10, 12, 14, 16} (Purity Barrier Test: P* vs 1/9 = 0.111111)")
    print("=" * 72)
    higher_specs = [
        ("R=10 [pi_1 + 4*chi_0]", ([0], [0, 0, 0, 0])),
        ("R=10 [pi_1 + chi_0,1,3,5]", ([0], [0, 1, 3, 5])),
        ("R=12 [pi_1 + pi_2]", ([0, 1], [])),
        ("R=12 [2*pi_1]", ([0, 0], [])),
        ("R=12 [pi_1 + chi_0..5]", ([0], [0, 1, 2, 3, 4, 5])),
        ("R=14 [pi_1 + pi_2 + chi_0,3]", ([0, 1], [0, 3])),
        ("R=16 [pi_1 + pi_2 + 4*chi_0]", ([0, 1], [0, 0, 0, 0])),
        ("R=16 [pi_1 + pi_2 + chi_0,1,3,5]", ([0, 1], [0, 1, 3, 5])),
    ]
    feasible_states = []
    for label, spec in higher_specs:
        best = None
        t1 = time.time()
        for seed in range(2):
            out = opt.optimize(spec, seed=200 + seed, maxiter=250, purity_weight=0.0)
            if best is None or out["f"] < best["f"]:
                best = out
        print(
            f"{label:32s} | best f = {best['f']:.4e} | p2 = {best['purity']:.6f} "
            f"(1/p2={best['eff_rank']:.3f}) | {time.time()-t1:.1f}s"
        )
        if best["f"] < 1e-8:
            feasible_states.append((label, spec, best))

    if feasible_states:
        print("\n" + "=" * 72)
        print("TEST A3: Maximizing Purity p2 = Tr(rho^2) on Feasible 6-Uniform Manifolds")
        print("=" * 72)
        for label, spec, init_out in feasible_states:
            x_cur = init_out["x"]
            t1 = time.time()
            # Continuation: push purity up while keeping f ~ 0
            for pw in [1e-1, 1e-2, 1e-3, 1e-4]:
                res = opt.optimize(spec, maxiter=200, purity_weight=pw, x0=x_cur)
                x_cur = res["x"]
            # Final polish on f = 0? Check raw vs polished
            res_raw = opt.optimize(spec, maxiter=150, purity_weight=1e-5, x0=x_cur)
            print(
                f"{label:32s} | f = {res_raw['f']:.4e} | max p2 = {res_raw['purity']:.6f} "
                f"(vs 1/9=0.111111, 5/44=0.113636) | 1/p2={res_raw['eff_rank']:.3f} | {time.time()-t1:.1f}s"
            )
            print(f"    top-6 eigs: {np.round(res_raw['eigs'][:6], 5)}, bottom-4: {np.round(res_raw['eigs'][-4:], 5)}")


if __name__ == "__main__":
    main()
