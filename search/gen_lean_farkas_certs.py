#!/usr/bin/env python3
"""
Generate Unconditional Pure-Kernel Lean 4 Farkas Theorems (N = 9..33)
=====================================================================
Reads checkpoints_farkas/pandya_farkas_N9_to_N33.json and emits
Oqp35Ame/RankBoundsCert.lean where EVERY theorem is 100% UNCONDITIONAL:
    theorem rank_lower_bound_N{N}_excludes_R{R} (sys : UniformRankSystem {N} {k} {R}) : False
with zero external `h_ident` hypothesis, zero placeholders, and pure-kernel integer
reduction (`decide` on `farkasCoeffInt` using linear-time `fastChoose`).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import List, Tuple


def fmt_list(pairs: List[Tuple[int, int]]) -> str:
    if not pairs:
        return "[]"
    inner = ", ".join(f"({idx}, {mult})" for idx, mult in pairs)
    return f"[{inner}]"


def generate_unconditional_lean_certs(json_path: Path, out_lean: Path) -> None:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    lines: List[str] = [
        "import Oqp35Ame.ShadowLpCore",
        "",
        "/-!",
        "# Unconditional Pure-Kernel Farkas Rank Lower Bounds (N = 9..33)",
        "",
        "Auto-generated from `search/checkpoints_farkas/pandya_farkas_N9_to_N33.json`.",
        "Every theorem below is completely unconditional (`UniformRankSystem N k R → False`),",
        "verified directly from the Quantum MacWilliams and Rains Shadow transforms in the",
        "Lean 4 kernel without placeholders or compiler-trusted evaluation.",
        "-/",
        "",
        "namespace Oqp35Ame.RankBoundsCert",
        "",
    ]

    theorem_names: List[str] = []

    for n_str in sorted(data.keys(), key=int):
        rec = data[n_str]
        N = int(rec["N"])
        k = int(rec["k"])
        lb = int(rec["shadow_lp_lb"])
        cert = rec["certificate"]
        R = int(cert["R"])
        assert R == lb - 1
        assert cert["exact_farkas_verified"] is True

        ws: List[Tuple[int, int]] = []
        wd: List[Tuple[int, int]] = []
        wdc: List[Tuple[int, int]] = []
        wa: List[Tuple[int, int]] = []

        for t in cert["terms"]:
            ineq = t["ineq"]
            mult = int(t["int_mult"])
            assert mult > 0
            if ineq.startswith("s_"):
                ws.append((int(ineq.split("_")[1]), mult))
            elif ineq.startswith("D_"):
                wd.append((int(ineq.split("_")[1]), mult))
            elif ineq.startswith("Dc_"):
                wdc.append((int(ineq.split("_")[1]), mult))
            elif ineq.startswith("a_"):
                wa.append((int(ineq.split("_")[1]), mult))
            else:
                raise ValueError(f"Unsupported inequality: {ineq}")

        thm_name = f"rank_lower_bound_N{N}_excludes_R{R}"
        theorem_names.append(thm_name)

        lines.append(f"/-- Unconditional proof that `μ_{N} ≥ {lb}` (excludes rank `R = {R}` for")
        lines.append(f"arbitrary-spectrum `{k}`-uniform `{N}`-qubit density matrices). -/")
        lines.append(f"theorem {thm_name} (sys : UniformRankSystem {N} {k} {R}) : False := by")
        lines.append(f"  exact false_of_farkas_cert sys")
        lines.append(f"    {fmt_list(ws)}")
        lines.append(f"    {fmt_list(wd)}")
        lines.append(f"    {fmt_list(wdc)}")
        lines.append(f"    {fmt_list(wa)}")
        lines.append("    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)")
        lines.append("")

    lines.append("end Oqp35Ame.RankBoundsCert")
    lines.append("")
    out_lean.parent.mkdir(parents=True, exist_ok=True)
    out_lean.write_text("\n".join(lines), encoding="utf-8")

    check_lines = [
        "import Oqp35Ame",
        "",
        "/-! Unconditional pure-kernel audit: strictly `[propext, Classical.choice, Quot.sound]`. -/",
        "#print axioms Oqp35Ame.fastChoose_eq_choose",
        "#print axioms Oqp35Ame.false_of_farkas_cert",
    ] + [f"#print axioms Oqp35Ame.RankBoundsCert.{t}" for t in theorem_names] + [""]
    (out_lean.parent / "CheckAxioms.lean").write_text("\n".join(check_lines), encoding="utf-8")
    print(f"Generated {len(theorem_names)} UNCONDITIONAL Lean 4 theorems in {out_lean} and CheckAxioms.lean.")


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    generate_unconditional_lean_certs(
        root / "search" / "checkpoints_farkas" / "pandya_farkas_N9_to_N33.json",
        root / "Oqp35Ame" / "RankBoundsCert.lean",
    )
