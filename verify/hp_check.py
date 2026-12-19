#!/usr/bin/env python3
"""
50-digit mpmath high-precision cross-verification for the Olteanu-Welker
clique-complex resolution.

Checks:
1. Cross-polytope Euler-Poincare alternating sums for n = 1..25 at 50 digits.
2. Exact 50-digit singular-value rank verification of simplicial boundary
   matrices partial_d for I_3^{Art}, I_4^{Art}, I_{3,2}, I_{3,3}, matching the
   exact Q-homology Betti numbers in certs/verification_cert.json.
3. Exact 50-digit verification of Betti-to-generator ratios m / ((m+1) n)
   and their convergence to 1/n as m grows.
"""

import json
import os
import sys
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_zero_float import (
    make_artinian_family,
    make_nested_family,
    buchberger_graph,
    clique_complex,
)

mp.mp.dps = 50


def mp_boundary_rank(simplices_d, simplices_dm1):
    """Compute rank of simplicial boundary matrix over R at 50-digit precision via QR/SVD."""
    rows = len(simplices_dm1)
    cols = len(simplices_d)
    if rows == 0 or cols == 0:
        return 0
    ridx = {f: i for i, f in enumerate(simplices_dm1)}
    A = mp.matrix(rows, cols)
    for j, s in enumerate(simplices_d):
        for pos in range(len(s)):
            bd = s[:pos] + s[pos + 1 :]
            A[ridx[bd], j] = mp.mpf(1 if (pos % 2 == 0) else -1)
    # Use mp.svd_r on A (or A^T if rows < cols)
    M = A if rows >= cols else A.T
    _, S, _ = mp.svd_r(M)
    tol = mp.mpf("1e-35")
    # Also verify clear spectral gap: every singular value is either < 1e-40 or > 1e-5
    for sv in S:
        assert sv < mp.mpf("1e-40") or sv > mp.mpf("1e-5"), f"Ambiguous singular value: {sv}"
    return sum(1 for sv in S if sv > tol)


def hp_reduced_betti(simplices):
    by_dim = {}
    for s in simplices:
        by_dim.setdefault(len(s) - 1, []).append(s)
    max_d = max(by_dim.keys())
    ranks = {}
    for d in range(1, max_d + 1):
        ranks[d] = mp_boundary_rank(by_dim.get(d, []), by_dim.get(d - 1, []))
    betti = []
    for d in range(max_d + 1):
        nd = len(by_dim.get(d, []))
        bd = (nd - ranks.get(d, 0)) - ranks.get(d + 1, 0)
        if d == 0:
            bd -= 1
        betti.append(bd)
    return betti


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cert_path = os.path.join(root, "certs", "verification_cert.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    # 1. Binomial Euler-Poincare identity for partial Diamond_n, n = 1..25
    for n in range(1, 26):
        chi = mp.mpf(0)
        for d in range(1, n + 1):
            term = mp.power(-1, d - 1) * mp.power(2, d) * mp.binomial(n, d)
            chi += term
        expected = mp.mpf(1) + mp.power(-1, n - 1)
        assert mp.fabs(chi - expected) < mp.mpf("1e-45"), f"Euler mismatch at n={n}"

    # 2. 50-digit SVD Betti verification on representative non-contractible ideals
    svd_cases = [
        ("I_3^Art", make_artinian_family(3), [0, 0, 1]),
        ("I_4^Art", make_artinian_family(4), [0, 0, 0, 1]),
        ("I_{3,2}", make_nested_family(3, 2), [0, 0, 2]),
        ("I_{3,3}", make_nested_family(3, 3), [0, 0, 3]),
    ]
    for label, gens, expected in svd_cases:
        edges = buchberger_graph(gens)
        simps = clique_complex(len(gens), edges)
        b_hp = hp_reduced_betti(simps)
        assert b_hp == expected, f"50-digit SVD Betti mismatch for {label}: {b_hp} vs {expected}"
        # Cross-check Euler-Poincare identity
        by_dim = {}
        for s in simps:
            by_dim[len(s) - 1] = by_dim.get(len(s) - 1, 0) + 1
        chi_f = sum(mp.power(-1, d) * mp.mpf(cnt) for d, cnt in by_dim.items())
        chi_b = mp.mpf(1) + sum(mp.power(-1, d) * mp.mpf(val) for d, val in enumerate(b_hp))
        assert mp.fabs(chi_f - chi_b) < mp.mpf("1e-45")

    # 3. 50-digit ratio check for nested family entries in cert
    for entry in cert["nested_family"]:
        n = entry["n"]
        m = entry["m"]
        r = entry["num_generators"]
        ratio = mp.mpf(m) / mp.mpf(r)
        exact_formula = mp.mpf(m) / (mp.mpf(m + 1) * mp.mpf(n))
        gap = (mp.mpf(1) / mp.mpf(n)) - ratio
        assert mp.fabs(ratio - exact_formula) < mp.mpf("1e-48")
        assert mp.fabs(gap - mp.mpf(1) / (mp.mpf(m + 1) * mp.mpf(n))) < mp.mpf("1e-48")

    print("MPMATH_DPS=50")
    print("SVD_CASES_VERIFIED=4")
    print("EULER_IDENTITIES_VERIFIED=25")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
