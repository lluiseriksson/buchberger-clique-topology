#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for the resolution of the
Olteanu-Welker conjecture on Cl(BuG(I)).

Uses mpmath/Fraction exact coordinates and reads certs/verification_cert.json.
"""

import json
import os
from fractions import Fraction
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Rectangle

mp.mp.dps = 50


def exact_circle_pt(radius_frac, angle_deg_frac):
    r = mp.mpf(radius_frac.numerator) / mp.mpf(radius_frac.denominator)
    th = mp.mpf(angle_deg_frac.numerator) / mp.mpf(angle_deg_frac.denominator) * mp.pi / mp.mpf(180)
    return (float(r * mp.cos(th)), float(r * mp.sin(th)))


def make_fig1(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.7))

    # --- Panel (a): Planar BuG(I_3^{Art}) = K_{2,2,2} ---
    # Outer triangle p_0, p_1, p_2 at radius 1.55; inner triangle q_0, q_1, q_2 rotated by 180 deg at radius 0.62
    p_angles = [Fraction(90), Fraction(210), Fraction(330)]
    q_angles = [Fraction(270), Fraction(30), Fraction(150)]
    p_pts = [exact_circle_pt(Fraction(31, 20), a) for a in p_angles]
    q_pts = [exact_circle_pt(Fraction(31, 50), a) for a in q_angles]

    # Shade 7 bounded triangles of Bu(I_3^{Art})
    # Central triangle {q0, q1, q2}
    ax1.add_patch(Polygon(q_pts, closed=True, facecolor="#dce9f7", edgecolor="none", zorder=1))
    # 3 side triangles {p_i, p_{i+1}, q_{i+2}} (i+2 mod 3) and 3 corner triangles {p_i, q_{i+1}, q_{i+2}}
    for i in range(3):
        j = (i + 1) % 3
        k = (i + 2) % 3
        ax1.add_patch(Polygon([p_pts[i], p_pts[j], q_pts[k]], closed=True, facecolor="#eef4fb", edgecolor="none", zorder=1))
        ax1.add_patch(Polygon([p_pts[i], q_pts[j], q_pts[k]], closed=True, facecolor="#d0e2f5", edgecolor="none", zorder=1))

    # Outer triangle highlight (dashed red halo indicating the 1 face in Cl \ Bu)
    outer_poly = Polygon(p_pts, closed=True, facecolor="none", edgecolor="#c0392b", linewidth=2.6, linestyle="--", zorder=3)
    ax1.add_patch(outer_poly)

    # Draw all 12 edges of K_{2,2,2}
    # p-p edges
    for i in range(3):
        j = (i + 1) % 3
        ax1.plot([p_pts[i][0], p_pts[j][0]], [p_pts[i][1], p_pts[j][1]], color="#1f3a5f", lw=1.6, zorder=2)
    # q-q edges
    for i in range(3):
        j = (i + 1) % 3
        ax1.plot([q_pts[i][0], q_pts[j][0]], [q_pts[i][1], q_pts[j][1]], color="#1f3a5f", lw=1.6, zorder=2)
    # p-q edges (all i != j)
    for i in range(3):
        for j in range(3):
            if i != j:
                ax1.plot([p_pts[i][0], q_pts[j][0]], [p_pts[i][1], q_pts[j][1]], color="#2c5282", lw=1.4, zorder=2)

    # Nodes and labels
    p_labels = [r"$p_0 = x_0^4$", r"$p_1 = x_1^4$", r"$p_2 = x_2^4$"]
    q_labels = [r"$q_0 = x_0 x_1^2 x_2^3$", r"$q_1 = x_0^3 x_1 x_2^2$", r"$q_2 = x_0^2 x_1^3 x_2$"]
    p_off = [(0.0, 0.17), (-0.30, -0.18), (0.30, -0.18)]
    q_off = [(0.0, -0.22), (0.42, 0.08), (-0.42, 0.08)]

    for i in range(3):
        ax1.scatter([p_pts[i][0]], [p_pts[i][1]], s=65, color="#c0392b", edgecolor="white", linewidth=1.2, zorder=5)
        ax1.text(p_pts[i][0] + p_off[i][0], p_pts[i][1] + p_off[i][1], p_labels[i],
                 ha="center", va="center", fontsize=8.8, color="#7b241c", fontweight="bold")
        ax1.scatter([q_pts[i][0]], [q_pts[i][1]], s=65, color="#1f4e79", edgecolor="white", linewidth=1.2, zorder=5)
        ax1.text(q_pts[i][0] + q_off[i][0], q_pts[i][1] + q_off[i][1], q_labels[i],
                 ha="center", va="center", fontsize=8.0, color="#154360")

    ax1.text(0.0, -1.52, r"Outer triangle $\{p_0,p_1,p_2\} \in \mathrm{Cl} \setminus \mathfrak{Bu}$ closes $D^2$ into $S^2$",
             ha="center", va="center", fontsize=8.3, color="#922b21")
    ax1.set_title(r"(a) $\mathfrak{BuG}(I_3^{\mathrm{Art}}) \cong K_{2,2,2}$: $\mathfrak{Bu} \cong D^2$, $\mathrm{Cl} \cong S^2$",
                  fontsize=9.8, pad=10)
    ax1.set_xlim(-1.95, 1.95)
    ax1.set_ylim(-1.72, 1.95)
    ax1.set_aspect("equal")
    ax1.axis("off")

    # --- Panel (b): Nested 2-shell BuG(I_{3,2}) -> S^2 v S^2 ---
    # Layer 0 (outer, r=1.60), Layer 1 (middle, r=0.88, rotated 180 deg), Layer 2 (inner, r=0.35, unrotated)
    l0 = [exact_circle_pt(Fraction(8, 5), a) for a in p_angles]
    l1 = [exact_circle_pt(Fraction(22, 25), a) for a in q_angles]
    l2 = [exact_circle_pt(Fraction(7, 20), a) for a in p_angles]

    # Shade shells
    ax2.add_patch(Polygon(l0, closed=True, facecolor="#f4f8fc", edgecolor="none", zorder=0))
    ax2.add_patch(Polygon(l1, closed=True, facecolor="#d6eaf8", edgecolor="none", zorder=1))
    ax2.add_patch(Polygon(l2, closed=True, facecolor="#aed6f1", edgecolor="none", zorder=2))

    # Highlight the 2 missing facets L_0 and L_1 (red dashed)
    ax2.add_patch(Polygon(l0, closed=True, facecolor="none", edgecolor="#c0392b", lw=2.3, linestyle="--", zorder=4))
    ax2.add_patch(Polygon(l1, closed=True, facecolor="none", edgecolor="#c0392b", lw=2.0, linestyle="--", zorder=4))

    # Draw all 21 edges: L0, L1, L2 triangles + shell 0 (L0-L1 unmatched) + shell 1 (L1-L2 unmatched)
    for layer, col in [(l0, "#1f3a5f"), (l1, "#1f4e79"), (l2, "#154360")]:
        for i in range(3):
            j = (i + 1) % 3
            ax2.plot([layer[i][0], layer[j][0]], [layer[i][1], layer[j][1]], color=col, lw=1.4, zorder=3)
    for la, lb, col in [(l0, l1, "#2c5282"), (l1, l2, "#2471a3")]:
        for i in range(3):
            for j in range(3):
                if i != j:
                    ax2.plot([la[i][0], lb[j][0]], [la[i][1], lb[j][1]], color=col, lw=1.2, zorder=3)

    for idx, (layer, col, tag) in enumerate([(l0, "#c0392b", "0"), (l1, "#d35400", "1"), (l2, "#1f4e79", "2")]):
        for i in range(3):
            ax2.scatter([layer[i][0]], [layer[i][1]], s=52 if idx < 2 else 42,
                        color=col, edgecolor="white", linewidth=1.0, zorder=5)

    # Minimal clean labels
    ax2.text(l0[0][0], l0[0][1] + 0.16, r"$L_0$ (outer, blocked)", ha="center", va="center", fontsize=8.3, color="#922b21", fontweight="bold")
    ax2.text(l1[1][0] + 0.34, l1[1][1] + 0.14, r"$L_1$ (shared, blocked)", ha="left", va="center", fontsize=8.0, color="#a04000", fontweight="bold")
    ax2.text(0.0, 0.0, r"$L_2$", ha="center", va="center", fontsize=8.3, color="#154360", fontweight="bold")
    ax2.text(0.0, -1.52, r"Two cross-polytope shells glued along $L_1$: $\mathrm{Cl} \simeq S^2 \vee S^2$",
             ha="center", va="center", fontsize=8.3, color="#154360")
    ax2.set_title(r"(b) Nested $\mathfrak{BuG}(I_{3,2})$ ($9$ gens, $21$ edges): $\widetilde{\beta}_2 = 2, \chi = 3$",
                  fontsize=9.8, pad=10)
    ax2.set_xlim(-1.95, 2.20)
    ax2.set_ylim(-1.72, 1.95)
    ax2.set_aspect("equal")
    ax2.axis("off")

    plt.tight_layout(pad=1.0)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2(cert, out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.3))

    # --- Panel (a): (n, r) exact contractibility phase diagram ---
    # Contractible region: n <= 2 (all r >= 1) OR r <= 5 (all n >= 1)
    ax1.add_patch(Rectangle((0.5, 0.5), 2.0, 17.5, facecolor="#d4efdf", edgecolor="none", alpha=0.85, zorder=0))
    ax1.add_patch(Rectangle((2.5, 0.5), 6.0, 5.0, facecolor="#d4efdf", edgecolor="none", alpha=0.85, zorder=0))
    # Non-contractible realizable region: n >= 3 and r >= 6
    ax1.add_patch(Rectangle((2.5, 5.5), 6.0, 12.5, facecolor="#fadbd8", edgecolor="none", alpha=0.75, zorder=0))

    # Boundary lines
    ax1.plot([2.5, 2.5], [5.5, 18.0], color="#1e8449", lw=2.0, linestyle="-", zorder=2)
    ax1.plot([2.5, 8.5], [5.5, 5.5], color="#1e8449", lw=2.0, linestyle="-", zorder=2)

    # Plot I_n^{Art} points (n, 2n) for n = 3..7
    ns_art = [e["n"] for e in cert["artinian_family"]]
    rs_art = [e["num_generators"] for e in cert["artinian_family"]]
    ax1.scatter(ns_art, rs_art, s=70, color="#c0392b", marker="D", edgecolor="white", linewidth=1.0,
                label=r"$I_n^{\mathrm{Art}}$ ($r = 2n$, $\mathrm{Cl} \cong S^{n-1}$)", zorder=5)

    # Plot nested I_{n,m} points (m >= 2)
    ns_nest = [e["n"] for e in cert["nested_family"] if e["m"] >= 2]
    rs_nest = [e["num_generators"] for e in cert["nested_family"] if e["m"] >= 2]
    ax1.scatter(ns_nest, rs_nest, s=55, color="#1f4e79", marker="o", edgecolor="white", linewidth=0.9,
                label=r"$I_{n,m}$ ($m \geq 2$, $\mathrm{Cl} \simeq \bigvee_m S^{n-1}$)", zorder=4)

    # Annotate sharp corner (3, 6)
    ax1.annotate(r"Sharp threshold $(n, r) = (3, 6)$", xy=(3.0, 6.0), xytext=(4.1, 7.6),
                 arrowprops=dict(arrowstyle="->", color="#7b241c", lw=1.2),
                 fontsize=8.3, color="#7b241c", fontweight="bold")

    ax1.text(1.5, 12.0, "Always\ncontractible\n($n \\leq 2$)", ha="center", va="center", fontsize=8.3, color="#145a32", fontweight="bold")
    ax1.text(5.5, 3.0, "Always contractible ($r \\leq 5$, all $n \\geq 1$)", ha="center", va="center", fontsize=8.3, color="#145a32", fontweight="bold")
    ax1.text(6.6, 15.8, "Non-contractible\nrealizable", ha="center", va="center", fontsize=8.3, color="#922b21", fontweight="bold")

    ax1.set_xlim(0.5, 8.2)
    ax1.set_ylim(0.5, 18.0)
    ax1.set_xticks(range(1, 9))
    ax1.set_yticks(range(2, 19, 2))
    ax1.set_xlabel(r"Number of variables $n$", fontsize=9.5)
    ax1.set_ylabel(r"Number of minimal generators $r$", fontsize=9.5)
    ax1.set_title(r"(a) Exact $(n, r)$ contractibility threshold (Theorem 1.2)", fontsize=9.8)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", fontsize=7.8, framealpha=0.92)

    # --- Panel (b): Top reduced Betti number m and Euler characteristic chi vs r for I_{n,m} ---
    styles = {
        3: ("#c0392b", "o", r"$n=3$: $\widetilde{\beta}_2 = m$, $\chi = 1 + m$"),
        4: ("#1f4e79", "s", r"$n=4$: $\widetilde{\beta}_3 = m$, $\chi = 1 - m$"),
        5: ("#1e8449", "^", r"$n=5$: $\widetilde{\beta}_4 = m$, $\chi = 1 + m$"),
    }
    for n_val, (col, mk, lbl) in styles.items():
        pts = [(e["num_generators"], e["m"], e["euler_char"]) for e in cert["nested_family"] if e["n"] == n_val]
        pts.sort()
        xs = [p[0] for p in pts]
        ms = [p[1] for p in pts]
        chis = [p[2] for p in pts]
        ax2.plot(xs, ms, color=col, marker=mk, lw=1.8, markersize=6, label=lbl)
        ax2.plot(xs, chis, color=col, marker=mk, lw=1.1, linestyle="--", markersize=4.5, alpha=0.65)

    ax2.axhline(1, color="#555555", lw=1.1, linestyle=":", label=r"Contractible Euler value $\chi = 1$")
    ax2.set_xlabel(r"Number of minimal generators $r = (m+1)n$", fontsize=9.5)
    ax2.set_ylabel(r"Solid: $\widetilde{\beta}_{n-1} = m$  |  Dashed: $\chi$", fontsize=9.5)
    ax2.set_title(r"(b) Exact homology and Euler characteristic of $I_{n,m}$", fontsize=9.8)
    ax2.set_xlim(5, 19)
    ax2.set_ylim(-3.0, 7.0)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", fontsize=7.5, framealpha=0.92)

    plt.tight_layout(pad=1.0)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    with open(os.path.join(root, "certs", "verification_cert.json"), "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    make_fig1(os.path.join(root, "figures", "fig1_octahedron_nested.pdf"))
    make_fig2(cert, os.path.join(root, "figures", "fig2_thresholds_betti.pdf"))
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
