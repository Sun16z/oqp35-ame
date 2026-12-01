#!/usr/bin/env python3
"""
Pure-Python (stdlib-only) verification of CWS 13-qubit circulant graphs:
computes exact min stabilizer weight d(G) and |U_{<=6}(G)| for all 64 circulant
graphs on 13 vertices to establish exact baseline numbers before LP/SA runs.
"""

N = 13
DIM = 1 << N


def circulant_rows(mask6):
    rows = [0] * N
    for d in range(1, 7):
        if (mask6 >> (d - 1)) & 1:
            for i in range(N):
                rows[i] |= (1 << ((i + d) % N)) | (1 << ((i - d) % N))
    return rows


def low_weight_stats(rows, max_w=6):
    min_w = 99
    cnt = 0
    # Gray-code incremental XOR for speed
    u = 0
    z = 0
    for step in range(1, DIM):
        g = step ^ (step >> 1)
        diff = g ^ u
        bit = diff.bit_length() - 1
        u = g
        z ^= rows[bit]
        w = (u | z).bit_count()
        if w < min_w:
            min_w = w
        if w <= max_w:
            cnt += 1
    return min_w, cnt


def main():
    stats = []
    for mask in range(64):
        rows = circulant_rows(mask)
        mw, cnt = low_weight_stats(rows, 6)
        conn = [d for d in range(1, 7) if (mask >> (d - 1)) & 1]
        stats.append((cnt, -mw, mask, conn))
    stats.sort()
    print("Top 6 circulant graphs on 13 vertices (by smallest |U_{<=6}(G)|):")
    for cnt, neg_mw, mask, conn in stats[:6]:
        print(f"  mask={mask:2d} conn={conn}  min_wt={-neg_mw}  |U_<=6|={cnt}")
    # Sanity checks: empty graph (mask=0) has min_wt=1 and sum_{j=1}^6 C(13,j)=4095
    empty = [s for s in stats if s[2] == 0][0]
    assert empty[0] == 4095 and -empty[1] == 1, empty
    print("PASS: Exact CWS stabilizer weight enumerator verified (empty graph |U_<=6|=4095, min_wt=1).")


if __name__ == "__main__":
    main()
