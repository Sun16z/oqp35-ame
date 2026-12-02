# Independent check of Pandya's AME(13,26) state (arXiv:2612.00509v1, Sec. IV.4)

State (Eq. 5, 8): ψ(x,y) ∝ (−1)^{f_G(x)} ω^{xᵀBy + f_C(y)}, x ∈ {0,1}¹³, y ∈ F₁₃¹³, parties labelled by F₁₃;
G = Paley graph, C = bipartite Cauchy graph between the nonzero squares Q and N = F₁₃∖Q, B from Eq. (8), H = 0.

## Method

Re-derived (not copied) the reduced-density-matrix entry for a 6-party cut A with traced set T:
summing the traced 13-level digits gives 13⁷·[C_TA δ + (B_AT)ᵀβ = 0]; summing the traced binary digits gives
∏_{j∈T}(1 + (−1)^{σ_j} ω^{c_j}) with σ = G_TA|β| mod 2, c = B_TA δ. Hence ρ_A = I/26⁶ iff C_TA has full column rank and
every nonzero β ∈ {0,±1}^A with a soluble equation has some j with σ_j = 1, c_j = 0 (this is the paper's Prop. 2).

`verify_ame13_26.py` checks this exactly over F₁₃ on **all 1716 cuts and all 728 nonzero β per cut**, with no symmetry
reduction and without the paper's Appendix F/G scalar reduction.

## Results

| check | result |
|---|---|
| C_TA full column rank | 1716 / 1716 cuts |
| signed conditions checked | 1,249,248 (matches the paper) |
| soluble conditions | 96,564 |
| violations | **0** → AME(13,26) verified |
| negative controls (`controls.py`): change one B entry / flip one Paley edge / B = 0 | 56–70 / 224 / 4992 violations (checker detects errors) |
| derivation vs. direct ρ_A on 60 random small instances (N=3,5; q=3) | 60 / 60 agree (14 AME, 46 not) |
| paper's scalar reduction (`check_reduction.py`): pairs (A, ±β) with G_TA\|β\| = 0 | 2496 (matches), all with Σβ_i P′_A(a_i) ≠ 0 |

Run: `../.venv_agent/bin/python -I verify_ame13_26.py` (≈1 s), `controls.py <this dir>`, `check_reduction.py`.
