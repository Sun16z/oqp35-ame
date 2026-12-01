# OQP #35: Rank Lower Bounds & Search Benchmarks for Absolutely Maximally Entangled States

A Lean 4.37.0-rc1 + exact rational Python research repository targeting Google DeepMind's **FormalConjectures Open Quantum Problem #35** (`AME(n, d)`) and extending **Pandya (arXiv:2611.17216v1, Nov 2026)** on the minimum rank $\mu_N$ of $\lfloor N/2 \rfloor$-uniform $N$-qubit mixed states.

## Main Contributions

### 1. Exact $R$-Decoupling Theorem & Universal Canonical Farkas Basis
For any odd $N = 2k+1$ and cut size $s \ge N - k$, every complementary subsystem $B = A^c$ of size $|B| = N - s \le k$ is maximally mixed ($\operatorname{Tr}(\rho_B^2) = 2^{-(N-s)}$). Consequently, the dual purity sum in Pandya's complementary purity bound $D_s^{\mathrm{c}} \ge 0$ is an **exact constant** independent of the unknown weight enumerators $\mathfrak{a}_{k+1}, \dots, \mathfrak{a}_N$:

$$B_N(s) = \sum_{j=0}^{s} \binom{N-j}{s-j} \mathfrak{b}_j = 2^{2s - N} \binom{N}{s}.$$

Dividing any dual Farkas combination $\sum_i \alpha_i \mathfrak{s}_i + \sum_{j=1}^m \beta_j D_j + D_s^{\mathrm{c}}$ by $R$ decouples $R$ completely and yields the universal rank lower bound:

$$\mu_N \ge \left\lceil \frac{2^{2s - N} \binom{N}{s}}{A_N} \right\rceil.$$

We identify the **universal canonical Farkas basis** across odd $N$:
- $N = 4m + 1$ ($m \ge 2$): $\{\mathfrak{s}_0, \dots, \mathfrak{s}_m, D_1, \dots, D_m, D_{3m+1}^{\mathrm{c}}\}$ ($2m+2$ terms)
- $N = 4m + 3$ ($m \ge 4$): $\{\mathfrak{s}_1, \dots, \mathfrak{s}_{m+1}, D_1, \dots, D_{m+1}, D_{3m+2}^{\mathrm{c}}\}$ ($2m+3$ terms)

### 2. Exact Rational Shadow LP Rank Lower Bounds ($N = 9..41$) & Lean 4 Formalization ($N = 9..33$)
Reproduces all 4 bounds of Pandya Prop. II.7 ($N = 9, 13, 15, 17 \implies \mu_N \ge 4, 9, 8, 23$) digit-for-digit and extends exact rational Farkas certificates up to $N = 41$:

| $N$ | $k$ | Pandya Prop. G.1 Packing LB | Exact Shadow LP LB ($\mu_N$) | Gain vs. Prop. G.1 | Lean 4 Pure-Kernel (`RankBoundsCert.lean`) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 9 | 4 | 1 | **4** | 4.00x | `rank_lower_bound_N9_excludes_R3` |
| 11 | 5 | 1 | **2** | 2.00x | `rank_lower_bound_N11_excludes_R1` |
| 13 | 6 | 2 | **9** | 4.50x | `rank_lower_bound_N13_excludes_R8` |
| 15 | 7 | 1 | **8** | 8.00x | `rank_lower_bound_N15_excludes_R7` |
| 17 | 8 | 2 | **23** | 11.50x | `rank_lower_bound_N17_excludes_R22` |
| 19 | 9 | 1 | **19** | 19.00x | `rank_lower_bound_N19_excludes_R18` |
| 21 | 10 | 3 | **56** | 18.67x | `rank_lower_bound_N21_excludes_R55` |
| 23 | 11 | 2 | **48** | 24.00x | `rank_lower_bound_N23_excludes_R47` |
| 25 | 12 | 5 | **140** | 28.00x | `rank_lower_bound_N25_excludes_R139` |
| 27 | 13 | 2 | **120** | 60.00x | `rank_lower_bound_N27_excludes_R119` |
| 29 | 14 | 8 | **399** | 49.88x | `rank_lower_bound_N29_excludes_R398` |
| 31 | 15 | 3 | **300** | 100.00x | `rank_lower_bound_N31_excludes_R299` |
| 33 | 16 | 12 | **859** | 71.58x | `rank_lower_bound_N33_excludes_R858` |
| 37 | 18 | 20 | **2,130** (canonical) | 106.5x | Symbolic SymPy verified (`470528/221`) |
| 41 | 20 | 34 | **5,281** (canonical) | 155.3x | Symbolic SymPy verified (`1705472/323`) |

### 3. Explicit Analytic Christoffel–Darboux / MRRW-1 Improvement Over Prop. G.1
Pairing our $R$-decoupling theorem with the explicit one-line quaternary Christoffel–Darboux kernel $Q(r) = (K_t(r) K_{t-1}(a) - K_{t-1}(r) K_t(a))^2 / (a - r)$ (using only $\mathfrak{b}_j \ge 0$, without shadow inequalities) yields an explicit analytic lower bound verified in exact `fractions.Fraction` arithmetic (`N = 25, 33`) and 60-digit `mpmath` precision up to $N = 401$:
- Pandya Prop. G.1 packing exponent: $1 - \frac{1}{2}\log_2 3 \approx 0.207519$
- Explicit $R$-decoupled MRRW-1 exponent: reaches **`0.3420`** at $N = 101$, **`0.4014`** at $N = 241$, and **`0.4444`** at $N = 401$ (more than **2.1x** Prop. G.1).

## Quick Verification

```bash
# 1. Verify Lean 4.37.0-rc1 build & pure-kernel axiom audit (0 sorry, 0 native_decide)
bash scripts/audit.sh

# 2. Reproduce exact rational Shadow LP Farkas certificates (N = 9..33)
cd search && uv run python shadow_lp_farkas.py --max-n 33

# 3. Reproduce symbolic R-decoupling closed-form analysis (N = 9..41)
cd search && uv run python analyze_farkas_closed_form.py
```
