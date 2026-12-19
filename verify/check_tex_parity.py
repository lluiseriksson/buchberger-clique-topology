#!/usr/bin/env python3
"""
Automated parity verifier between paper/main.tex, certs/verification_cert.json,
lean/BuchbergerClique.lean, and lean/AuditAxioms.lean.

Checks:
1. Real cells of Table 1 (tab:artinian) match certs/verification_cert.json.
2. Real cells of Table 2 (tab:nested) match certs/verification_cert.json.
3. All 16 Lean theorem names in Table 4 (tab:lean) match lean/AuditAxioms.lean
   and lean/BuchbergerClique.lean verbatim.
4. Canonical author spelling "Lluis Eriksson" (zero accented variants).
5. Zero em-dash, en-dash, or prose double-dash tokens in paper/main.tex.
"""

import json
import os
import re
import sys


def parse_tuple(cell: str) -> list[int]:
    s = cell.strip().strip("$").strip()
    assert s.startswith("(") and s.endswith(")"), f"Expected tuple cell, got {cell!r}"
    inner = s[1:-1].strip()
    if not inner:
        return []
    return [int(x.strip()) for x in inner.split(",")]


def parse_int(cell: str) -> int:
    s = cell.strip().strip("$").strip()
    return int(s)


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    pat = re.compile(
        r"\\label\{" + re.escape(label) + r"\}.*?\\midrule(.*?)\\bottomrule",
        re.DOTALL,
    )
    m = pat.search(tex)
    assert m is not None, f"Could not locate table with label {label}"
    body = m.group(1)
    rows = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%") or line == r"\addlinespace":
            continue
        assert line.endswith(r"\\"), f"Unexpected table row format in {label}: {line!r}"
        line = line[:-2].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def main() -> None:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    tex_path = os.path.join(root, "paper", "main.tex")
    cert_path = os.path.join(root, "certs", "verification_cert.json")
    audit_path = os.path.join(root, "lean", "AuditAxioms.lean")
    lean_path = os.path.join(root, "lean", "BuchbergerClique.lean")

    with open(tex_path, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    with open(audit_path, "r", encoding="utf-8") as f:
        audit_src = f.read()
    with open(lean_path, "r", encoding="utf-8") as f:
        lean_src = f.read()

    # 1. Single \documentclass check
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"

    # 2. Canonical author check
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical \\author{Lluis Eriksson}"
    for bad in ["Lluís", r"Llu\'is", r"Llu\'{\i}s", r"Llu\'\i s"]:
        assert bad not in tex, f"Forbidden accented author token found: {bad!r}"

    # 3. Zero em-dash / en-dash / prose double-dash
    assert "\u2014" not in tex, "Em-dash found in paper/main.tex"
    assert "\u2013" not in tex, "En-dash found in paper/main.tex"
    # Strip \texttt{...} and CLI flags (--check, --fresh) before checking for prose '--'
    tex_no_tt = re.sub(r"\\texttt\{[^}]*\}", "", tex)
    tex_no_flags = tex_no_tt.replace("--check", "").replace("--fresh", "")
    assert "--" not in tex_no_flags, "Prose double-dash '--' found in paper/main.tex"

    # 4. Table 1 (tab:artinian) parity
    art_rows = extract_table_rows(tex, "tab:artinian")
    art_cert = cert["artinian_family"]
    assert len(art_rows) == len(art_cert), f"Table 1 row mismatch: {len(art_rows)} vs {len(art_cert)}"
    for row, c in zip(art_rows, art_cert):
        assert len(row) == 7
        assert parse_int(row[0]) == c["n"]
        assert parse_int(row[1]) == c["num_generators"]
        assert parse_int(row[2]) == c["num_edges"]
        assert parse_tuple(row[3]) == c["f_vector"]
        assert parse_int(row[4]) == c["euler_char"]
        assert parse_int(row[5]) == c["bu_facets"]
        b_top = parse_int(row[6])
        assert b_top == 1
        if "reduced_betti_F2" in c:
            assert c["reduced_betti_F2"][-1] == b_top
        if "reduced_betti_Q" in c:
            assert c["reduced_betti_Q"][-1] == b_top

    # 5. Table 2 (tab:nested) parity
    nest_rows = extract_table_rows(tex, "tab:nested")
    nest_cert = cert["nested_family"]
    assert len(nest_rows) == len(nest_cert), f"Table 2 row mismatch: {len(nest_rows)} vs {len(nest_cert)}"
    for row, c in zip(nest_rows, nest_cert):
        assert len(row) == 8
        nm = parse_tuple(row[0])
        assert nm == [c["n"], c["m"]]
        assert parse_int(row[1]) == c["num_generators"]
        assert parse_int(row[2]) == c["num_edges"]
        assert parse_tuple(row[3]) == c["f_vector"]
        assert parse_int(row[4]) == c["euler_char"]
        assert parse_int(row[5]) == c["diff_cl_minus_bu_count"]
        b_top = parse_int(row[6])
        assert b_top == c["m"]
        assert c["reduced_betti_F2"][-1] == b_top
        if "reduced_betti_Q" in c:
            assert c["reduced_betti_Q"][-1] == b_top
        bps_vec = parse_tuple(row[7])
        assert bps_vec == list(range(c["m"], 0, -1))
        if "bps_subcomplex_top_betti_at_Lt" in c:
            assert bps_vec == c["bps_subcomplex_top_betti_at_Lt"]

    # 6. Table 4 (tab:lean) parity with AuditAxioms.lean and BuchbergerClique.lean
    lean_rows = extract_table_rows(tex, "tab:lean")
    tex_theorems = [row[0].replace(r"\_", "_") for row in lean_rows]
    audit_theorems = re.findall(r"#print axioms BuchbergerClique\.([A-Za-z0-9_]+)", audit_src)
    assert len(tex_theorems) == 16, f"Expected 16 Lean theorems in Table 4, got {len(tex_theorems)}"
    assert tex_theorems == audit_theorems, (
        f"Lean theorem order/set mismatch:\n  tex:   {tex_theorems}\n  audit: {audit_theorems}"
    )
    for thm in tex_theorems:
        assert re.search(rf"^theorem\s+{re.escape(thm)}\b", lean_src, re.MULTILINE), (
            f"Theorem {thm} not found in lean/BuchbergerClique.lean"
        )

    # 7. Exhaustive counts parity
    ex = cert["exhaustive_small_graphs"]
    assert cert["ast_audit"] == [0, 0, 0]
    assert ex["r5_total_graphs"] == 1024 and ex["r5_with_H_ge2_nonzero"] == 0
    assert ex["r6_total_graphs"] == 32768 and ex["r6_with_H2_nonzero"] == 15
    assert ex["r6_H2_nonzero_all_isomorphic_to_K222"] is True
    assert "1{,}024" in tex and "32{,}768" in tex

    print("TEX_PARITY_TABLE1_ROWS=" + str(len(art_rows)))
    print("TEX_PARITY_TABLE2_ROWS=" + str(len(nest_rows)))
    print("TEX_PARITY_LEAN_THEOREMS=" + str(len(tex_theorems)))
    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
