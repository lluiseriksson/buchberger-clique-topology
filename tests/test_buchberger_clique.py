#!/usr/bin/env python3
"""
Pytest verification and adversarial negative-control suite for the resolution
of the Olteanu-Welker conjecture on Cl(BuG(I)).
"""

import json
import os
import sys
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "verify"))

from verify_zero_float import (
    audit_ast_zero_float,
    divides,
    properly_divides,
    lcm_vec,
    is_antichain,
    is_strongly_generic,
    buchberger_graph,
    clique_complex,
    f_vector_and_euler,
    exact_reduced_betti_q,
    exact_reduced_betti_f2,
    make_artinian_family,
    make_nested_family,
    subcomplex_at_multidegree,
)


def test_zero_float_ast_audit():
    vpath = os.path.join(ROOT, "verify", "verify_zero_float.py")
    assert audit_ast_zero_float(vpath) == (0, 0, 0)


def test_two_variables_always_path():
    cases = [
        [(5, 0), (3, 1), (2, 2), (1, 4), (0, 7)],
        [(10, 1), (7, 2), (4, 5), (2, 6), (1, 9)],
        [(3, 0)],
        [(4, 1), (1, 3)],
    ]
    for gens in cases:
        assert is_antichain(gens)
        edges = buchberger_graph(gens)
        assert edges == [(i, i + 1) for i in range(len(gens) - 1)]
        simps = clique_complex(len(gens), edges)
        _, chi = f_vector_and_euler(simps)
        assert chi == 1
        assert all(b == 0 for b in exact_reduced_betti_q(simps))


def test_artinian_cross_polytope_family():
    for n in (3, 4, 5):
        gens = make_artinian_family(n)
        assert len(gens) == 2 * n
        assert is_antichain(gens)
        assert is_strongly_generic(gens)
        edges = buchberger_graph(gens)
        assert len(edges) == 2 * n * (n - 1)
        simps = clique_complex(2 * n, edges)
        _, chi = f_vector_and_euler(simps)
        assert chi == 1 + ((-1) ** (n - 1))
        assert chi != 1
        betti = exact_reduced_betti_q(simps)
        assert betti == [0] * (n - 1) + [1]


def test_nested_wedge_of_spheres_family():
    for n, m in [(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2)]:
        gens = make_nested_family(n, m)
        assert len(gens) == (m + 1) * n
        assert is_antichain(gens)
        assert is_strongly_generic(gens)
        edges = buchberger_graph(gens)
        assert len(edges) == (n * (n - 1) * (3 * m + 1)) // 2
        simps = clique_complex(len(gens), edges)
        _, chi = f_vector_and_euler(simps)
        assert chi == 1 + ((-1) ** (n - 1)) * m
        betti = exact_reduced_betti_q(simps)
        assert betti == [0] * (n - 1) + [m]


def test_bps_cellular_resolution_failure():
    # For I_3^{Art}, Cl(BuG)[m_all] has H_2 = Q != 0, whereas Bu(I_3^{Art}) is contractible.
    gens = make_artinian_family(3)
    edges = buchberger_graph(gens)
    simps = clique_complex(6, edges)
    m_all = lcm_vec(gens)
    sub = subcomplex_at_multidegree(gens, simps, m_all)
    assert exact_reduced_betti_q(sub) == [0, 0, 1]
    # Remove the single blocked facet {0, 1, 2} -> yields Bu(I_3^{Art}), which is acyclic!
    bu_simps = [s for s in simps if not any(properly_divides(w, lcm_vec([gens[v] for v in s])) for w in gens)]
    assert len(simps) - len(bu_simps) == 1
    assert exact_reduced_betti_q(bu_simps) == [0, 0, 0]


def test_squarefree_positive_control():
    # Every squarefree monomial ideal has BuG(I) = K_r (complete graph, contractible).
    gens = [(1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1), (1, 0, 0, 1), (1, 0, 1, 0), (0, 1, 0, 1)]
    assert is_antichain(gens)
    edges = buchberger_graph(gens)
    assert len(edges) == 15  # K_6
    simps = clique_complex(6, edges)
    assert exact_reduced_betti_q(simps) == [0, 0, 0, 0, 0, 0]


def test_adversarial_wrong_divisibility_predicate_fails():
    # Negative control: replacing strict-in-support proper divisibility with ordinary
    # strict divisibility (w | lcm(u,v) with w not in {u, v}) breaks connectivity even
    # on the squarefree ideal I = (xy, yz, xz) in k[x,y,z]:
    # Under proper divisibility, BuG(I) = K_3 (3 edges, contractible).
    # Under ordinary divisibility, each third generator divides xyz = lcm of the other two,
    # yielding 0 edges (3 isolated vertices, H_0 = Q^2 != 0).
    gens = [(1, 1, 0), (0, 1, 1), (1, 0, 1)]
    assert is_antichain(gens)
    true_edges = buchberger_graph(gens)
    assert len(true_edges) == 3
    wrong_edges = []
    for i in range(3):
        for j in range(i + 1, 3):
            lv = lcm_vec((gens[i], gens[j]))
            if not any(divides(w, lv) and w != gens[i] and w != gens[j] for w in gens):
                wrong_edges.append((i, j))
    assert len(wrong_edges) == 0
    simps_wrong = clique_complex(3, wrong_edges)
    assert exact_reduced_betti_q(simps_wrong) == [2]


def test_adversarial_non_antichain_rejected():
    # Negative control: adding a redundant multiple breaks antichain predicate.
    gens = make_artinian_family(3) + [(4, 1, 0)]
    assert not is_antichain(gens)


def test_adversarial_unit_ideal_breaks_join_formula():
    # Negative control for Proposition 1.5(a): "nonzero proper" hypothesis is essential!
    # If I = (1) (not proper) and J = I_3^{Art}, then I + J = (1) has 1 generator (point),
    # NOT 1 + 6 = 7 generators!
    g_unit = [(0, 0)]
    assert not is_antichain(g_unit)  # (0,0) rejected as non-proper!
    # Even if someone takes MinGen((1) + J) = {(0,0,0,0,0)}, it has 1 vertex, whereas
    # the join Delta^0 * S^2 has 7 vertices!
    g_j = make_artinian_family(3)
    assert len(g_j) + 1 == 7 != 1


def test_adversarial_r5_never_noncontractible():
    # Verify any 5-vertex sub-ideal of I_3^{Art} has contractible Cl(BuG)!
    gens6 = make_artinian_family(3)
    for drop in range(6):
        sub5 = [gens6[i] for i in range(6) if i != drop]
        assert is_antichain(sub5)
        e5 = buchberger_graph(sub5)
        s5 = clique_complex(5, e5)
        assert exact_reduced_betti_q(s5) == [0] * (max(len(x) for x in s5))


def test_certificate_parity():
    cert_path = os.path.join(ROOT, "certs", "verification_cert.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    assert cert["ast_audit"] == [0, 0, 0]
    assert cert["exhaustive_small_graphs"]["r5_with_H_ge2_nonzero"] == 0
    assert cert["exhaustive_small_graphs"]["r6_with_H2_nonzero"] == 15
    assert cert["exhaustive_small_graphs"]["r6_H2_nonzero_all_isomorphic_to_K222"] is True
