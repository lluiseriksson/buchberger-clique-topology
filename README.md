# Disproof of the Olteanu-Welker Conjecture on the Clique Complex of the Buchberger Graph

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the manuscript and complete multi-layer verification suite accompanying the paper *Disproof of the Olteanu-Welker Conjecture on the Clique Complex of the Buchberger Graph*, which resolves Conjecture 2.9 of Olteanu and Welker (*The Buchberger resolution*, J. Commut. Algebra **8** (2016), no. 4, 571-587; `arXiv:1409.2041v2`) across all variable counts $n \ge 1$, generator counts $r \ge 1$, and homological degrees $k \ge 0$.

## Summary of Results

1. **Universal Simple Connectedness (Theorem 1.1):** For every $n \ge 1$ and every nonzero proper monomial ideal $I \subsetneq \mathbb{k}[x_1,\dots,x_n]$, $|\operatorname{Cl}(\mathfrak{BuG}(I))|$ is simply connected with $\widetilde{H}_0 = \widetilde{H}_1 = 0$.
2. **Sharp Thresholds (Theorem 1.2):** $\operatorname{Cl}(\mathfrak{BuG}(I))$ is contractible whenever $n \le 2$ (for all $r \ge 1$) or $r \le 5$ (for all $n \ge 1$). At $r = 6$ (any $n \ge 1$), contractibility fails if and only if $\mathfrak{BuG}(I) \cong K_{2,2,2}$, via a universal flag-complex bound proving that for every $k \ge 1$ and every finite graph $H$ on $r \ge 1$ vertices, $r < 2(k+1) \implies \widetilde{H}_k(\operatorname{Cl}(H);\mathbb{Z}) = 0$, and at $r = 2(k+1)$, $\widetilde{H}_k(\operatorname{Cl}(H);\mathbb{Z}) \neq 0 \iff H \cong K_{2,\dots,2}$ ($k+1$ parts of size $2$).
3. **Artinian Strongly Generic Cross-Polytope Family (Theorem 1.3):** For every $n \ge 3$, an explicit Artinian strongly generic ideal $I_n^{\mathrm{Art}}$ on $2n$ generators satisfies $\mathfrak{BuG}(I_n^{\mathrm{Art}}) \cong K_{2,\dots,2}$, $\operatorname{Cl}(\mathfrak{BuG}(I_n^{\mathrm{Art}})) \cong \partial\Diamond_n \cong S^{n-1}$, and $\mathfrak{Bu}(I_n^{\mathrm{Art}}) = \operatorname{Sc}(I_n^{\mathrm{Art}}) = \partial\Diamond_n \setminus \{L_0\} \cong D^{n-1}$. This achieves simultaneous sharpness at $(n, r) = (3, 6)$ and fails the Bayer-Peeva-Sturmfels criterion over every field $\mathbb{k}$.
4. **Nested Strongly Generic Family (Theorem 1.4):** For every $n \ge 3$ and $m \ge 1$, an explicit strongly generic ideal $I_{n,m}$ on $(m+1)n$ generators satisfies $\operatorname{Cl}(\mathfrak{BuG}(I_{n,m})) \setminus \mathfrak{Bu}(I_{n,m}) = \{L_0,\dots,L_{m-1}\}$ and $|\operatorname{Cl}(\mathfrak{BuG}(I_{n,m}))| \simeq \bigvee_{r=1}^m S^{n-1}$, giving $\widetilde{H}_{n-1} \cong \mathbb{Z}^m$ and $\chi = 1 + (-1)^{n-1} m \neq 1$.
5. **Disjoint-Variable Join, Ambient Extension, and Complete $(N,r)$ Counterexample Existence (Proposition 1.5):** For nonzero proper monomial ideals $I \subsetneq \mathbb{k}[X]$ and $J \subsetneq \mathbb{k}[Y]$ in disjoint variable sets, $\operatorname{Cl}(\mathfrak{BuG}(I+J)) \cong \operatorname{Cl}(\mathfrak{BuG}(I)) * \operatorname{Cl}(\mathfrak{BuG}(J))$; variable extension realizes $\bigvee_{r=1}^m S^d$ in $\mathbb{k}[x_0,\dots,x_{N-1}]$ for all $N \ge 3$, $2 \le d \le N-1$, and $m \ge 1$; and partial-outer-layer truncation of $I_{n,m}$ produces strongly generic non-contractible ideals with non-exact $\mathcal{F}_{\operatorname{Cl}(\mathfrak{BuG})}$ for every $(N, r)$ with $N \ge 3$ and $r \ge 6$.

## Verification Suite

All mathematical proofs in `paper/main.tex` are completely self-contained. The repository provides four independent computational and formal verification layers:

```bash
# Layer 1: Zero-float exact integer / Q / F2 verification & AST (0,0,0) self-audit
python verify/verify_zero_float.py

# Layer 2: 50-digit mpmath high-precision SVD & Euler-Poincare cross-checks
python verify/hp_check.py

# Layer 3: Unit and adversarial negative-control test suite
pytest -v -W error

# Manuscript table/Lean parity audit
python verify/check_tex_parity.py

# Layer 4: Pure-Init Lean 4.36.0 verification (16 universal theorems, [propext, Quot.sound])
cd lean
lake build
lake env lean AuditAxioms.lean
lake env leanchecker --fresh BuchbergerClique
cd ..

# File integrity check (Linux LF line endings enforced via .gitattributes)
sha256sum --check SHA256SUMS
```

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Full self-contained manuscript and compiled A4 PDF.
- `verify/verify_zero_float.py`: Exact arithmetic verifier (emits `certs/verification_cert.json`).
- `verify/hp_check.py`: 50-digit `mpmath` cross-check script.
- `verify/check_tex_parity.py`: Automated TeX table, author, dash, and Lean inventory parity check.
- `tests/test_buchberger_clique.py`: 11 `pytest` positive and adversarial negative tests.
- `lean/BuchbergerClique.lean`, `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization of 16 universal combinatorial, algebraic, and Euler-characteristic theorems (exact axioms: `[propext, Quot.sound]`).
- `figures/make_figures.py`, `figures/*.pdf`: Deterministic figure generator and publication PDFs.
- `certs/verification_cert.json`: Exact verification certificate.
- `SHA256SUMS`: SHA-256 checksums of all tracked source, certificate, and PDF artifacts.
