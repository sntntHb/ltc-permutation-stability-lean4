# Locally Testable Codes with Permutation Coefficients (Chapman–Lubotzky Problem 6.10) in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4814](https://img.shields.io/badge/unsolved--science-PR_%234814-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4814)
[![Verify Lean 4](https://github.com/sntntHb/ltc-permutation-stability-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/ltc-permutation-stability-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076074.svg)](https://doi.org/10.5281/zenodo.25076074)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles proof of three sharp infinite-family theorems advancing **Problem 6.10** (*Locally testable codes with permutation coefficients*) from Michael Chapman and Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II: Examples, Applications and Open problems* (`arXiv:2311.06706`, *Advances in Mathematics*, 2025; `FORM-20210`).

## Main Results

1. **Orbit-Dual Syndrome Identity & Strict Degree-Preserving Stability Transfer (`orbit_syndrome_identity`, `small_defect_exact_rounding`, `ltc_strict_permutation_stability`, `ltc_multiorbit_strict_stability`):** For every $(p/q)$-locally testable binary code $A \in M_{m \times n}(\mathbb F_2)$ with minimum distance $d \le n$ and every finite disjoint union of commuting-involution orbits of arbitrary total degree $N = \sum_r 2^{k_r}$, there exists a strict degree $N$ homomorphism $\varphi \in \mathrm{Hom}(\mathcal P_A, \mathrm{Sym}(N))$ with

$$
d_h(\psi, \varphi) \;\le\; \frac{6}{\kappa \delta}\,\varepsilon_{\mathrm{lin}}(\psi),
$$

uniformly independent of $n, m, N$ (and matching $1/\kappa$ with zero loss in the small-defect regime).
2. **Sharp Constant-Distance Flexible Instability of $\mathcal P_0$ (`er_order_two`, `er_comm_defect`, `er_flexible_dist_lower_bound`):** Via the left-regular action of the extraspecial 2-group $E_r = D_8 * \dots * D_8$ ($N = 2^{2r+1}$), $\varepsilon_{\mathrm{ord}} = 0$ and $\varepsilon_{\mathrm{comm}} = 1/(2r) \to 0$, while for all $M \ge 2^{2r+1}$ and all commuting $\varphi : \mathrm{Fin}(2r) \to \mathrm{Perm}\,M$, $d_h(f_r, \varphi) \ge 1/4$.
3. **2-Step Nilpotent Blocking by Code Minimum Distance (`nilpotent_blocking_delta_sq`):** Any bi-additive commutator pairing from a 2-step nilpotent lift satisfying $A$ modulo $Z$ is either identically zero or satisfies $\varepsilon_{\mathrm{comm}} \ge \delta^2$, blocking all extraspecial / 2-step nilpotent obstructions for linear-distance codes.

*Scope note:* Extending stability from commuting involutions and 2-step nilpotent lifts to arbitrary non-commuting maps $f : S \to \mathrm{Sym}(N)$ for asymptotically good LTCs (which would resolve Problem 6.8) remains open.

## Files

- [`Form20210.lean`](Form20210.lean) — 2,195-line standalone pure Lean 4 (`Init`-only) formalization (all 8 main theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (exact `Fraction` arithmetic) checking Theorem A across Repetition $[5,1,5]$, Hamming $[7,4,3]$, Hadamard $[7,3,4]$, Theorem B1 on $E_r$ ($r = 1..4$), and Theorem B2 exhaustively on Hadamard $[7,3,4]$.
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean Form20210.lean
python3 verify_all.py
```
