#!/usr/bin/env python3
"""
Pure-Python (stdlib-only) mathematical verification of the group-orbit
and Z_13 eigenspace decompositions used in ame13_rank_search.py.
"""

import itertools

N = 13
K = 6
DIM = 1 << N


def apply_perm(subset, perm):
    return tuple(sorted(perm[i] for i in subset))


def cyclic_shift(x, s=1):
    s %= N
    if s == 0:
        return x
    return ((x << s) | (x >> (N - s))) & (DIM - 1)


def count_orbits(perms):
    seen = set()
    sizes = []
    for cut in itertools.combinations(range(N), K):
        if cut in seen:
            continue
        orb = {apply_perm(cut, p) for p in perms}
        seen.update(orb)
        sizes.append(len(orb))
    assert sum(sizes) == 1716
    return len(sizes), sorted(set(sizes))


def main():
    z13 = [tuple((i + t) % N for i in range(N)) for t in range(N)]
    d13 = [tuple((m * i + t) % N for i in range(N)) for m in (1, 12) for t in range(N)]
    agl39 = [tuple((m * i + t) % N for i in range(N)) for m in (1, 3, 9) for t in range(N)]

    c_z13, s_z13 = count_orbits(z13)
    c_d13, s_d13 = count_orbits(d13)
    c_agl39, s_agl39 = count_orbits(agl39)

    assert c_z13 == 132 and s_z13 == [13], (c_z13, s_z13)
    assert c_d13 == 76 and s_d13 == [13, 26], (c_d13, s_d13)
    assert c_agl39 == 48 and s_agl39 == [13, 39], (c_agl39, s_agl39)

    # Verify Z_13 basis orbit partition: 2 fixed + 630 free orbits of size 13
    seen = [False] * DIM
    fixed, free = 0, 0
    for x in range(DIM):
        if seen[x]:
            continue
        cur, sz = x, 0
        while not seen[cur]:
            seen[cur] = True
            cur = cyclic_shift(cur, 1)
            sz += 1
        if sz == 1:
            fixed += 1
        else:
            assert sz == 13
            free += 1
    assert fixed == 2 and free == 630 and fixed + 13 * free == DIM

    # Verify 3-cycles of Z_13 eigenspaces under multiplication by 3 mod 13
    triples = [(1, 3, 9), (2, 6, 5), (4, 12, 10), (7, 8, 11)]
    flat = [m for t in triples for m in t]
    assert sorted(flat) == list(range(1, 13))
    for a, b, c in triples:
        assert (3 * a) % 13 == b and (3 * b) % 13 == c and (3 * c) % 13 == a

    # Verify exact eigenspace mapping: B_m[tau1_idx] lies in E_{3m mod 13}, B_m[r_idx] lies in E_{13-m}
    import cmath, math
    def permute_idx(x, perm):
        y = 0
        for i in range(N):
            if (x >> i) & 1:
                y |= 1 << perm[i]
        return y

    tau1 = tuple((3 * i) % N for i in range(N))
    r_perm = tuple((-i) % N for i in range(N))
    # Build one test eigenvector in E_m (m=1) from orbit of x=1
    m = 1
    omega = cmath.exp(2j * math.pi * m / N)
    v = [0j] * DIM
    cur = 1
    for t in range(N):
        v[cur] = omega ** (-t) / math.sqrt(N)
        cur = cyclic_shift(cur, 1)
    # Check S v = omega^1 v (where (S v)[x] = v[S^{-1} x])
    for x in range(DIM):
        sv_x = v[cyclic_shift(x, -1)]
        assert abs(sv_x - omega * v[x]) < 1e-12
    # Check w_tau[x] = v[tau1(x)] satisfies S w_tau = omega^{3m} w_tau
    w_tau = [v[permute_idx(x, tau1)] for x in range(DIM)]
    omega3 = cmath.exp(2j * math.pi * (3 * m) / N)
    for x in range(DIM):
        assert abs(w_tau[cyclic_shift(x, -1)] - omega3 * w_tau[x]) < 1e-12
    # Check w_r[x] = v[r_perm(x)] satisfies S w_r = omega^{13-m} w_r
    w_r = [v[permute_idx(x, r_perm)] for x in range(DIM)]
    omega_r = cmath.exp(2j * math.pi * (N - m) / N)
    for x in range(DIM):
        assert abs(w_r[cyclic_shift(x, -1)] - omega_r * w_r[x]) < 1e-12

    print(
        f"PASS: Z_13={c_z13} orbits (sizes {s_z13}), "
        f"D_13={c_d13} orbits (sizes {s_d13}), "
        f"AGL(1,13)_39={c_agl39} orbits (sizes {s_agl39}), "
        f"basis=2+630*13=8192, eigenspace mappings (3m & -m mod 13) verified."
    )


if __name__ == "__main__":
    main()
