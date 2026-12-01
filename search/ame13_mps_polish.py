#!/usr/bin/env python3
"""
PyTorch MPS (Apple Silicon M4 GPU) Fast Polish for 13-Qubit 6-Uniform Mixed States
==================================================================================
Loads an existing checkpoint (default: checkpoints_compress/ame13_compress_R15_StratA.npz)
and runs fast batched optimization over all 1716 6-qubit cuts on Apple Silicon MPS GPU
using split real/imaginary float32 tensors (100% native Metal GEMM, zero complex64 fallback).

If MPS float32 drives max_frob below --fp64-handoff (default 5e-4), automatically hands off
to exact float64 SciPy L-BFGS-B on CPU to test convergence to < 1e-10.

Usage:
  .venv_agent/bin/python ame13_mps_polish.py --ckpt checkpoints_compress/ame13_compress_R15_StratA.npz --steps 500
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import time
from pathlib import Path
from typing import Dict, Tuple

import numpy as np
import torch
from scipy.optimize import minimize

N = 13
K = 6
DIM = 1 << N          # 8192
DIM_A = 1 << K        # 64
DIM_AC = 1 << (N - K) # 128
INV_DIM_A = 1.0 / DIM_A


def build_all_1716_perms() -> Tuple[np.ndarray, np.ndarray]:
    cuts = list(itertools.combinations(range(N), K))
    num_cuts = len(cuts)
    perms = np.empty((num_cuts, DIM), dtype=np.int64)
    inv_perms = np.empty((num_cuts, DIM), dtype=np.int64)
    xs = np.arange(DIM, dtype=np.int64)
    for c_idx, cut in enumerate(cuts):
        cut_set = set(cut)
        comp = [q for q in range(N) if q not in cut_set]
        a_bits = np.zeros(DIM, dtype=np.int64)
        for j, q in enumerate(cut):
            a_bits |= ((xs >> q) & 1) << j
        ac_bits = np.zeros(DIM, dtype=np.int64)
        for j, q in enumerate(comp):
            ac_bits |= ((xs >> q) & 1) << j
        flat = (a_bits << (N - K)) | ac_bits
        inv_perms[c_idx] = flat
        p = np.empty(DIM, dtype=np.int64)
        p[flat] = xs
        perms[c_idx] = p
    return perms, inv_perms


@torch.no_grad()
def mps_loss_and_grad(
    V_re: torch.Tensor,
    V_im: torch.Tensor,
    perms_t: torch.Tensor,
    inv_perms_t: torch.Tensor,
    eye_scaled: torch.Tensor,
    batch_size: int = 156,
) -> Tuple[float, float, torch.Tensor, torch.Tensor]:
    """
    Exact analytical Wirtinger gradient on MPS using native float32 batched matmul:
      M = A + i B   (B_cuts, 64, 128*R)
      rho_re = A A^T + B B^T
      rho_im = B A^T - A B^T
      diff_re = rho_re - (1/64) I,  diff_im = rho_im
      grad_M_re = (4/1716) * (diff_re A - diff_im B)
      grad_M_im = (4/1716) * (diff_re B + diff_im A)
    """
    num_cuts = perms_t.shape[0]
    rank = V_re.shape[1]
    inv_num = 1.0 / num_cuts
    scale = 4.0 * inv_num

    loss_sum = 0.0
    max_err_sq = 0.0
    g_re = torch.zeros_like(V_re)
    g_im = torch.zeros_like(V_im)

    for b0 in range(0, num_cuts, batch_size):
        b1 = min(num_cuts, b0 + batch_size)
        B = b1 - b0
        p_idx = perms_t[b0:b1]          # (B, 8192)
        A = V_re[p_idx].view(B, DIM_A, DIM_AC * rank)
        Bm = V_im[p_idx].view(B, DIM_A, DIM_AC * rank)

        At = A.transpose(1, 2)
        Bt = Bm.transpose(1, 2)

        diff_re = torch.bmm(A, At) + torch.bmm(Bm, Bt) - eye_scaled
        diff_im = torch.bmm(Bm, At) - torch.bmm(A, Bt)

        err_sq = (diff_re * diff_re + diff_im * diff_im).sum(dim=(1, 2))  # (B,)
        loss_sum += float(err_sq.sum().item())
        b_max = float(err_sq.max().item())
        if b_max > max_err_sq:
            max_err_sq = b_max

        gM_re = scale * (torch.bmm(diff_re, A) - torch.bmm(diff_im, Bm))
        gM_im = scale * (torch.bmm(diff_re, Bm) + torch.bmm(diff_im, A))

        gM_re = gM_re.view(B, DIM, rank)
        gM_im = gM_im.view(B, DIM, rank)

        # Scatter-add back via inv_perms: out[x] += gM[inv_perm[x]] -> equivalent to gather!
        inv_idx = inv_perms_t[b0:b1]    # (B, 8192)
        # Gather along dim=1 for each cut in batch:
        b_arange = torch.arange(B, device=V_re.device)[:, None]
        g_re += gM_re[b_arange, inv_idx].sum(dim=0)
        g_im += gM_im[b_arange, inv_idx].sum(dim=0)

    return loss_sum * inv_num, math.sqrt(max(max_err_sq, 0.0)), g_re, g_im


def audit_fp64(V: np.ndarray, perms: np.ndarray) -> Dict[str, object]:
    rank = V.shape[1]
    eye_scaled = INV_DIM_A * np.eye(DIM_A, dtype=np.complex128)
    max_frob = 0.0
    max_entry = 0.0
    mean_sq = 0.0
    batch_size = 44
    for b0 in range(0, perms.shape[0], batch_size):
        b1 = min(perms.shape[0], b0 + batch_size)
        B = b1 - b0
        M = V[perms[b0:b1]].reshape(B, DIM_A, DIM_AC * rank)
        diff = np.matmul(M, np.swapaxes(M.conj(), 1, 2)) - eye_scaled[None, :, :]
        err_sq = np.real(np.sum(diff.conj() * diff, axis=(1, 2)))
        mean_sq += float(np.sum(err_sq))
        max_frob = max(max_frob, math.sqrt(max(float(np.max(err_sq)), 0.0)))
        max_entry = max(max_entry, float(np.max(np.abs(diff))))
    gram = V.conj().T @ V
    evals = np.sort(np.maximum(np.linalg.eigvalsh(gram), 0.0))[::-1]
    return {
        "rank_cols": rank,
        "eff_rank_1e8": int(np.sum(evals > 1e-8)),
        "trace": float(np.real(np.trace(gram))),
        "mean_sq_1716": mean_sq / perms.shape[0],
        "max_frob_1716": max_frob,
        "max_entry_1716": max_entry,
        "spectrum": [round(float(x), 6) for x in evals],
    }


def fp64_lbfgs_polish(
    V_init: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    maxiter: int = 100,
    tol: float = 1e-10,
) -> np.ndarray:
    rank = V_init.shape[1]
    eye_scaled = INV_DIM_A * np.eye(DIM_A, dtype=np.complex128)
    num_cuts = perms.shape[0]
    inv_num = 1.0 / num_cuts
    ev = [0]
    t0 = time.perf_counter()
    best = {"V": V_init.copy(), "max_err": 1e9}

    class HitTol(Exception):
        pass

    def fun_grad(x: np.ndarray) -> Tuple[float, np.ndarray]:
        ev[0] += 1
        n = DIM * rank
        V = (x[:n] + 1j * x[n:]).reshape(DIM, rank)
        loss_sum = 0.0
        max_err = 0.0
        grad_V = np.zeros_like(V)
        for b0 in range(0, num_cuts, 44):
            b1 = min(num_cuts, b0 + 44)
            B = b1 - b0
            M = V[perms[b0:b1]].reshape(B, DIM_A, DIM_AC * rank)
            diff = np.matmul(M, np.swapaxes(M.conj(), 1, 2)) - eye_scaled[None, :, :]
            err_sq = np.real(np.sum(diff.conj() * diff, axis=(1, 2)))
            loss_sum += float(np.sum(err_sq))
            max_err = max(max_err, math.sqrt(max(float(np.max(err_sq)), 0.0)))
            g_M = (4.0 * inv_num) * np.matmul(diff, M)
            g_flat = g_M.reshape(B, DIM, rank)
            for k in range(B):
                grad_V += g_flat[k][inv_perms[b0 + k]]
        loss = loss_sum * inv_num
        if max_err < best["max_err"]:
            best["max_err"] = max_err
            best["V"] = V.copy()
        if ev[0] == 1 or ev[0] % 20 == 0:
            print(
                f"  [FP64-LBFGS ev {ev[0]:4d}] unif_sq={loss:.3e}  max_frob={max_err:.3e}  "
                f"t={time.perf_counter()-t0:.1f}s",
                flush=True,
            )
        if max_err <= tol:
            raise HitTol()
        return loss, np.concatenate([grad_V.real.ravel(), grad_V.imag.ravel()])

    x0 = np.concatenate([V_init.real.ravel(), V_init.imag.ravel()])
    try:
        res = minimize(fun_grad, x0, method="L-BFGS-B", jac=True, options={"maxiter": maxiter, "maxcor": 30})
        n = DIM * rank
        V_out = (res.x[:n] + 1j * res.x[n:]).reshape(DIM, rank)
    except HitTol:
        V_out = best["V"]
        print(f"  [FP64-LBFGS] EARLY STOP: reached max_frob <= {tol:.1e}!", flush=True)
    return V_out / np.linalg.norm(V_out)


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="PyTorch MPS M4 GPU polish for 13-qubit 6-uniform mixed states.")
    p.add_argument(
        "--ckpt",
        type=str,
        default="checkpoints_compress/ame13_compress_R15_StratA.npz",
        help="Input .npz checkpoint containing V",
    )
    p.add_argument("--steps", type=int, default=500, help="Number of optimization steps on MPS")
    p.add_argument("--opt", type=str, default="lbfgs", choices=["lbfgs", "adam"], help="Optimizer on MPS")
    p.add_argument("--lr", type=float, default=1.0, help="Learning rate (1.0 for LBFGS, e.g. 1e-3 for Adam)")
    p.add_argument("--history", type=int, default=40, help="LBFGS history_size")
    p.add_argument("--batch-size", type=int, default=156, help="Cut batch size on MPS (1716 = 11 * 156)")
    p.add_argument("--log-every", type=int, default=25, help="Log every N steps")
    p.add_argument("--fp64-handoff", type=float, default=5e-4, help="Run FP64 L-BFGS-B if MPS max_frob drops below this")
    p.add_argument("--fp64-iters", type=int, default=80, help="FP64 polish iterations if triggered")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    device = torch.device("mps" if torch.backends.mps.is_available() else "cpu")
    ckpt_path = Path(args.ckpt)
    data = np.load(ckpt_path)
    V_np = data["V"].astype(np.complex128)
    rank = V_np.shape[1]

    print(f"=== PyTorch MPS Polish: ckpt={ckpt_path.name}, R={rank}, device={device}, opt={args.opt}, steps={args.steps} ===")
    t0 = time.perf_counter()
    perms, inv_perms = build_all_1716_perms()
    aud0 = audit_fp64(V_np, perms)
    print(
        f"Initial FP64 audit: unif_sq={aud0['mean_sq_1716']:.3e}, max_frob={aud0['max_frob_1716']:.3e}, "
        f"eff_rank={aud0['eff_rank_1e8']}, setup={time.perf_counter()-t0:.2f}s",
        flush=True,
    )

    perms_t = torch.from_numpy(perms).to(device)
    inv_perms_t = torch.from_numpy(inv_perms).to(device)
    eye_scaled = (INV_DIM_A * torch.eye(DIM_A, device=device, dtype=torch.float32)).unsqueeze(0)

    # Pack [V_re, V_im] as a single parameter tensor of shape (2, 8192, R)
    V_param = torch.nn.Parameter(
        torch.stack(
            [
                torch.from_numpy(V_np.real.astype(np.float32)),
                torch.from_numpy(V_np.imag.astype(np.float32)),
            ],
            dim=0,
        ).to(device)
    )

    t_opt = time.perf_counter()
    best_loss = float("inf")
    best_max_frob = float("inf")
    best_V_cpu = V_np.copy()

    if args.opt == "lbfgs":
        # SciPy L-BFGS-B driving MPS float32 gradient evaluator is much more stable than torch.optim.LBFGS
        # because SciPy maintains double-precision curvature pairs & exact strong Wolfe line search!
        ev = [0]

        def scipy_mps_eval(x_f64: np.ndarray) -> Tuple[float, np.ndarray]:
            ev[0] += 1
            n = DIM * rank
            v_re_t = torch.from_numpy(x_f64[:n].astype(np.float32).reshape(DIM, rank)).to(device)
            v_im_t = torch.from_numpy(x_f64[n:].astype(np.float32).reshape(DIM, rank)).to(device)
            loss, max_frob, g_re_t, g_im_t = mps_loss_and_grad(
                v_re_t, v_im_t, perms_t, inv_perms_t, eye_scaled, batch_size=args.batch_size
            )
            nonlocal best_loss, best_max_frob, best_V_cpu
            if loss < best_loss:
                best_loss = loss
                best_max_frob = max_frob
                best_V_cpu = (x_f64[:n] + 1j * x_f64[n:]).reshape(DIM, rank).copy()
            if ev[0] == 1 or ev[0] % args.log_every == 0:
                print(
                    f"  [MPS-LBFGS ev {ev[0]:4d}] unif_sq={loss:.3e}  max_frob={max_frob:.3e}  "
                    f"t={time.perf_counter()-t_opt:.1f}s",
                    flush=True,
                )
            g_np = np.concatenate(
                [
                    g_re_t.cpu().numpy().astype(np.float64).ravel(),
                    g_im_t.cpu().numpy().astype(np.float64).ravel(),
                ]
            )
            return loss, g_np

        x0 = np.concatenate([V_np.real.ravel(), V_np.imag.ravel()])
        res = minimize(
            scipy_mps_eval,
            x0,
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": args.steps, "maxcor": args.history, "ftol": 1e-16, "gtol": 1e-10},
        )
        print(
            f"MPS-LBFGS finished: nit={res.nit}, nfev={res.nfev}, msg={res.message}, "
            f"best_sq={best_loss:.3e}, best_max_frob={best_max_frob:.3e}, t={time.perf_counter()-t_opt:.1f}s",
            flush=True,
        )
    else:
        optimizer = torch.optim.Adam([V_param], lr=args.lr)
        scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(optimizer, T_max=args.steps, eta_min=args.lr * 0.05)
        for step in range(1, args.steps + 1):
            optimizer.zero_grad()
            loss, max_frob, g_re_t, g_im_t = mps_loss_and_grad(
                V_param.data[0], V_param.data[1], perms_t, inv_perms_t, eye_scaled, batch_size=args.batch_size
            )
            V_param.grad = torch.stack([g_re_t, g_im_t], dim=0)
            optimizer.step()
            scheduler.step()
            if loss < best_loss:
                best_loss = loss
                best_max_frob = max_frob
                vp = V_param.detach().cpu().numpy()
                best_V_cpu = (vp[0].astype(np.float64) + 1j * vp[1].astype(np.float64))
            if step == 1 or step % args.log_every == 0 or step == args.steps:
                print(
                    f"  [MPS-Adam step {step:4d}/{args.steps}] unif_sq={loss:.3e}  max_frob={max_frob:.3e}  "
                    f"t={time.perf_counter()-t_opt:.1f}s",
                    flush=True,
                )

    best_V_cpu /= np.linalg.norm(best_V_cpu)
    aud_mps = audit_fp64(best_V_cpu, perms)
    print(f"\nPost-MPS FP64 audit: {aud_mps}", flush=True)

    V_final = best_V_cpu
    aud_final = aud_mps
    if aud_mps["max_frob_1716"] <= args.fp64_handoff:
        print(f"\nTriggered FP64 L-BFGS-B final polish ({args.fp64_iters} iters)...", flush=True)
        V_final = fp64_lbfgs_polish(best_V_cpu, perms, inv_perms, maxiter=args.fp64_iters, tol=1e-10)
        aud_final = audit_fp64(V_final, perms)
        print(f"Final FP64 audit: {aud_final}", flush=True)

    out_stem = ckpt_path.with_name(f"{ckpt_path.stem}_mps{args.steps}")
    np.savez_compressed(f"{out_stem}.npz", V=V_final)
    Path(f"{out_stem}.json").write_text(
        json.dumps({"input_ckpt": str(ckpt_path), "initial_audit": aud0, "final_audit": aud_final}, indent=2),
        encoding="utf-8",
    )
    print(f"Saved polished checkpoint to {out_stem}.npz and {out_stem}.json")


if __name__ == "__main__":
    main()
