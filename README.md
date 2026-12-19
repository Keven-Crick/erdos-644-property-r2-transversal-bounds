# Upper Bounds on Transversal Numbers of $k$-Uniform Hypergraphs with Property $(r, 2)$ for $r \in \{8, 9, 10\}$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25379820.svg)](https://doi.org/10.5281/zenodo.25379820) · **Zenodo (PDF + archive):** [10.5281/zenodo.25379820](https://zenodo.org/records/25379820) (Concept DOI: [10.5281/zenodo.25379819](https://doi.org/10.5281/zenodo.25379819)) · **Writeup:** [kevencrick.com/p/erdos-644-property-r2-transversal-bounds/](https://kevencrick.com/p/erdos-644-property-r2-transversal-bounds/)

- **Author:** Keven Crick (Independent Researcher, `kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))
- **Version:** `v1.0.0` (December 18, 2026)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE`)
- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`)
- **Formalization & Verification Kit:** `repro/lean/Erdos644Restart.lean` (4,797 lines, pure Lean `4.37.0` `Init`, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only), `repro/receipts/lean_verification_receipt.json`, and fail-closed zero-dependency Python 3 verifier `repro/verify_all.py`.

---

## 1. Summary of Certified Bounds

For any vertex type $V$ with decidable equality (`[DecidableEq V]`) and any (finite or infinite) $k$-uniform hypergraph $\mathcal{H} : \mathrm{List}\,V \to \mathrm{Prop}$ satisfying property $(r, 2)$ (Erdős Problem #644):

| $r$ | Bins $B = r - 3$ | Complete-Hypergraph Lower Bound ($\forall k \ge 1$) | Prior Upper Bound | Certified Upper Bound (`PropR`, $\forall k \ge 1$) | `PropRDist` Exact Cutoff ($k \ge k_0$) | Lean 4.37.0 Theorem (`Erdos644Restart.lean`) |
|---:|---:|---|---|---|---|---|
| **$8$** | $5$ | $\lceil 5k/7 \rceil \approx 0.7143k$ | $\lfloor 21k/25 \rfloor + 2 = 0.8400k + 2$ (Xiang 2026) | **$\lfloor 4k/5 \rfloor + 2 = 0.8000k + 2$** *(strictly `<` Xiang for all $k \ge 21$; proven $k \ge 25$ in Lean)* | $k \ge 7$ ($\max(7, \cdot)$ for $k \ge 1$) | `erdos644_r8_4_5` |
| **$9$** | $6$ | $\lceil 2k/3 \rceil \approx 0.6667k$ | $\lfloor 21k/25 \rfloor + 2$ (Xiang 2026, monotone from $r=8$); $\lceil 7k/8 \rceil$ (FFKW 1999) | **$\lfloor 11k/15 \rfloor + 2 \approx 0.7333k + 2$** *(`<=` Xiang for all $k$, strictly `<` for $k \ge 8$; strictly `<` FFKW for all $k \ge 12$)* | $k \ge 9$ ($\max(8, \cdot)$ for $k \ge 1$) | `erdos644_r9_11_15` |
| **$10$** | $7$ | $\lceil 3k/5 \rceil = 0.6000k$ | $\lfloor 21k/25 \rfloor + 2$ (Xiang 2026, monotone from $r=8$); $\lceil 7k/8 \rceil$ (FFKW 1999) | **$\lfloor 17k/25 \rfloor + 2 = 0.6800k + 2$** *(`<=` Xiang for all $k$, strictly `<` for $k \ge 4$; strictly `<` FFKW for all $k \ge 10$)* | $k \ge 11$ ($\max(9, \cdot)$ for $k \ge 1$) | `erdos644_r10_17_25` |

**Scope Boundary:** The case $r = 7$ (the Erdős Problem #644 $3k/4$ conjecture) is outside the scope of this release and remains open.

**Prior-Art Attribution:** The exact values of `f(k,r)` for `r in {3,4,5,6}` are due to Erdős–Fon-Der-Flaass–Kostochka–Tuza (1992). The general bound `f(k,r) <= ceil(7k/8)` for `r >= 7` is due to Fon-Der-Flaass–Kostochka–Woodall (1999) (property `(7,2)`, then monotone in `r`). Xiang's kernel-verified `floor(21k/25) + 2` for `r = 8` ([`doi:10.5281/zenodo.25101124`](https://doi.org/10.5281/zenodo.25101124)) also bounds `r = 9, 10` by monotonicity (property `(r+1,2)` implies property `(r,2)`), so it is the prior explicit fixed-`r` bound for `r in {8, 9, 10}`. Kostochka (2002, *Transversals in uniform hypergraphs with property (p,2)*, Combinatorica 22, [`doi:10.1007/s004930200013`](https://doi.org/10.1007/s004930200013)) proves the large-`p` asymptotic bound `f(k, p) <= 1.3k / (sqrt(p) - o(sqrt(p)))` (where setting `o(sqrt(p)) = 0` at `p = 8, 9, 10` falls below the complete-hypergraph lower bounds `5/7, 2/3, 3/5`, confirming the `o(sqrt(p))` term is non-negligible and the asymptotic bound does not apply at fixed `r in {8, 9, 10}`). Priority is unassessed.

---

## 2. Independent Verification

Verify manifest integrity and run the fail-closed verifier (including 3 mandatory failing negative controls):

```sh
sha256sum --strict -c SHA256SUMS
(cd repro && sha256sum --strict -c SHA256SUMS)
python3 -IB repro/verify_all.py
```

To independently elaborate the Lean `4.37.0` proof (`commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, Release) from scratch (~25–50 s, ~1.35 GB peak RSS, zero external imports):

```sh
lean -j 1 -M 2048 -D maxHeartbeats=400000 repro/lean/Erdos644Restart.lean
# or via the fail-closed wrapper:
python3 -IB repro/verify_all.py --lean "$(command -v lean)"
```

Expected output: exit code `0`, `0` errors, `0` warnings, and all `16 / 16` `#print axioms` lines reporting strictly `[propext, Classical.choice, Quot.sound]`.
