# FORM-20210: Stability of Homomorphisms, Coverings and Cocycles II (`arXiv:2311.06706`)

**Status:** `SOLVED_PART` — Three sharp infinite-family theorems advancing **Problem 6.10** (*Locally testable codes with permutation coefficients*) of M. Chapman & A. Lubotzky (`arXiv:2311.06706`, *Advances in Mathematics*, 2025), proved from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, 2,195 lines) and independently verified in Python. Extending stability to arbitrary non-commuting maps (which would resolve Problem 6.8) remains open.

---

## 1. Source Audit & Literature Review through December 2026

From the verbatim arXiv source of Michael Chapman and Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II: Examples, Applications and Open problems* (`arXiv:2311.06706` v3, April 2024; published in *Advances in Mathematics*, 2025), the open problems and conjectures stated in the paper are:

1. **Problem 1.3 (Gromov):** Bounded-degree $d$-dimensional $\mathbb F_2$-coboundary expanders for $d \ge 3$ ($d=2$ resolved in Section 5 of the paper). Still open for $d \ge 3$.
2. **Conjecture 6.1:** $h_1({}_\Gamma \backslash \mathcal{B}, \mathrm{Sym}) > 0$ for cocompact lattices $\Gamma$ in high-rank $p$-adic simple Lie groups (implies non-sofic groups via Theorem 6.3 / Gohla–Thom). *Still open.*
3. **Problem 6.2 (Gromov, Weiss):** Existence of non-sofic groups. *Still open.*
4. **Problem 6.4 (Bounded coboundary expanders in permutations):** Infinite family of uniformly bounded-degree connected finite polygonal complexes with $h_0^B(\mathcal X_m, \mathrm{Sym}), h_1^B(\mathcal X_m, \mathrm{Sym}) \ge \lambda > 0$. *Still open.*
5. **Problem 6.5 (Bounded cocycle expanders with large cosystoles in permutations):** Uniform lower bound on $h_0, h_1, \mathrm{CoSyst}_1$ with $\mathrm{Sym}$ coefficients. *Still open.*
6. **Section 6.3 (Random models):** Stability rate of random Linial–Meshulam complexes in the mid-range. *Still open.*
7. **Conjecture 6.6 (Steinberg vs. GKKL presentations):** Uniform lower bound on $h_1(\mathrm{Steinberg}, \mathrm{Sym})$ for $\mathrm{SL}_n(\mathbb F_p)$ (fixed $n$, $p \to \infty$) vs. $h_1(\mathrm{GKKL}, \mathrm{Sym}) \to 0$ as $n$ or $p \to \infty$. *Still open.*
8. **Problem 6.8 (Efficient stability in permutations):** Family of finite groups with $\mathrm{polylog}(|G|)$ presentation complexity and $\rho(\varepsilon) = \mathrm{polyloglog}(|G|)\cdot \varepsilon^c$ permutation stability. *Still open for permutations* (the unitary Hilbert–Schmidt analogue was established by Chapman–Vidick–Yuen, `arXiv:2311.04681`, *Discrete Analysis* 2026; the motivating Aldous–Lyons conjecture was refuted by Bowen–Chapman–Lubotzky–Vidick in `arXiv:2408.00110` via subgroup tests without resolving permutation efficient stability).
9. **Problem 6.10 (Locally testable codes with permutation coefficients):** Given $A \in M_{m \times n}(\mathbb F_2)$, consider the presentation $\mathcal P_A$ of $\mathbb F_2^k$, where $k = n - \mathrm{rank}(A)$, with generators $S = \{x_1, \dots, x_n\}$ and relations $\{x_i^2\}$, $\{[x_i, x_j]\}$, $\{\prod_j x_j^{A_{ij}}\}$. While $\mathrm{Sym}(2)$-stability is equivalent to $\mathbb F_2$ local testability of $\ker(A)$, determine what can be said about the stability rate of $\mathcal P_A$ for arbitrary $\mathrm{Sym}(N)$ coefficients. *Still open — targeted here.*
10. **Section 6.4 (Metric geometry question):** Existence of a dimension-free Poincaré-type inequality on $U(n)/\mathrm{Sym}(n)$. *Still open.*

---

## 2. Main Results on Problem 6.10

We prove three sharp, infinite-family theorems in exact arithmetic from first principles.

### Theorem A: Exact Orbit-Dual Syndrome Identity and Strict Stability Transfer for Commuting Involutions

Let $A \in M_{m \times n}(\mathbb{F}_2)$ define a binary linear code $C = \ker(A) \subseteq \mathbb{F}_2^n$ with minimum distance $d \le n$ ($\delta = d/n > 0$) and $(p/q)$-local testability ($\kappa = p/q$, meaning $\frac{\mathrm{wt}(Av)}{m} \ge \kappa \cdot \frac{d_H(v, C)}{n}$ for all $v \in \mathbb{F}_2^n$).

Any homomorphism $\psi \in \mathrm{Hom}(\mathbb{F}_2^n, \mathrm{Sym}(N))$ (an exact solution to the order-2 and commutation relations of $\mathcal P_A$, of arbitrary degree $N$) decomposes into a finite disjoint union of orbits, each modeled by a translation action `orbitAction B` on $\mathbb{F}_2^k \simeq \mathrm{Fin}(2^k)$ for $B : \mathrm{Fin}\,k \to \mathbb{F}_2^n$ with dual evaluation map $\mathrm{evalW}_B : \mathbb{F}_2^k \to \mathbb{F}_2^n$.

1. **Exact Orbit-Dual Syndrome Identity (`orbit_syndrome_identity`):**

$$
\sum_{i=1}^m d_h^{\mathrm{num}}\!\left(\mathrm{evalWord}(\psi_B, A_i), \mathrm{Id}\right) = 2 \sum_{x \in \mathbb{F}_2^k} \mathrm{wt}\!\left(A \cdot \mathrm{evalW}_B(x)\right),
$$

   i.e., $\varepsilon_{\mathrm{lin}}(\psi_B) = 2\,\mathbb{E}_{u \sim \mathbb{F}_2^k}[\mathrm{wt}(A\cdot \mathrm{evalW}_B(u))/m]$.

2. **Small-Defect Exact Linear Rounding (`small_defect_exact_rounding`):**
   Whenever $12 \sum_{x \in \mathbb{F}_2^k} d_H(\mathrm{evalW}_B(x), C) < d \cdot 2^k$, Markov's inequality and pigeonhole on $\mathbb{F}_2^k$ force $3\,d_H(\mathrm{evalW}_B(u), C) < d$ for *every* $u \in \mathbb{F}_2^k$. Hence the nearest-codeword map $\Phi : \mathbb{F}_2^k \to C$ is unique and **strictly linear**, yielding a basis $B'$ whose action `orbitAction B'` satisfies `IsCodeHom A (orbitAction B')` at **exact** Hamming distance:

$$
\sum_{j=1}^n d_h^{\mathrm{num}}\!\left(\psi_B(j), \psi_{B'}(j)\right) = 2 \sum_{x \in \mathbb{F}_2^k} d_H\!\left(\mathrm{evalW}_B(x), C\right).
$$

   In normalized form, $d_h(\psi_B, \psi_{B'}) \le \frac{1}{\kappa}\varepsilon_{\mathrm{lin}}(\psi_B)$ — matching the $\mathrm{Sym}(2)$ local testability constant with **zero loss**.

3. **Global Strict Degree-Preserving Transfer (`ltc_strict_permutation_stability` & `ltc_multiorbit_strict_stability`):**
   Combining the small-defect rounding with trivial-homomorphism rounding in the large-defect regime ($d \cdot 2^k \le 12 \eta_{\mathrm{sum}}$), and lifting across any finite disjoint union of orbits of arbitrary total degree $N = \sum_r 2^{k_r}$, there exists a **strict** (same-degree $N$, no flexible enlargement required) homomorphism $\varphi \in \mathrm{Hom}(\mathcal P_A, \mathrm{Sym}(N))$ satisfying:

$$
p \cdot m \cdot d \sum_{j=1}^n d_h^{\mathrm{num}}(\psi(j), \varphi(j)) \;\le\; 6 \cdot q \cdot n^2 \sum_{i=1}^m d_h^{\mathrm{num}}\!\left(\mathrm{evalWord}(\psi, A_i), \mathrm{Id}\right),
$$

   i.e., $d_h(\psi, \varphi) \le \frac{6}{\kappa \delta}\,\varepsilon_{\mathrm{lin}}(\psi)$, uniformly independent of $n, m, N$.

### Theorem B1: Sharp Constant-Distance Flexible Instability of the Unconstrained Presentation $\mathcal P_0$

For the zero-check presentation $\mathcal P_0 = \langle x_1, \dots, x_{2r} \mid x_i^2 = 1,\, [x_i, x_j] = 1 \rangle$ of $\mathbb{F}_2^{2r}$ ($n = 2r$), we construct the left-regular action `erGen r : Fin (2 * r) -> Perm (2^(2*r+1))` of the extraspecial 2-group $E_r = D_8 * \dots * D_8$ ($r$-fold central product):

1. **Zero order-2 defect (`er_order_two`):** $\forall j,\; f_r(j)^2 = \mathrm{Id}$ ($\varepsilon_{\mathrm{ord}} = 0$).
2. **Exact vanishing commutation defect (`er_comm_defect`):**

$$
\sum_{i, j \in [2r]} d_h^{\mathrm{num}}([f_r(i), f_r(j)], \mathrm{Id}) = (2r)\cdot 2^{2r+1} \implies \varepsilon_{\mathrm{comm}}(f_r) = \frac{1}{2r} = \frac{1}{n} \to 0.
$$

3. **Uniform constant flexible distance (`er_flexible_dist_lower_bound`):**
   For **every** $M \ge 2^{2r+1}$ and **every** commuting tuple $\varphi : \mathrm{Fin}(2r) \to \mathrm{Perm}\,M$:

$$
4 \sum_{j=1}^{2r} d_h^{\mathrm{num}}(f_r(j), \varphi(j)) \;\ge\; (2r) \cdot M \implies d_h(f_r, \mathrm{Hom}(\mathbb{F}_2^{2r}, \mathrm{Sym})) \ge \frac{1}{4}.
$$

   This sharpens the known $h_1(\mathcal P_0, \mathrm{Sym}) = O(1/n)$ bound to a uniform $\Omega(1)$ distance separation at vanishing defect $1/n$, ruling out *any* dimension-free stability rate function $\rho(\varepsilon) \to 0$ for $\mathcal P_0$.

### Theorem B2: Blocking of 2-Step Nilpotent Obstructions by Code Minimum Distance

For any linear code $A \in M_{m \times n}(\mathbb{F}_2)$ with minimum distance $d$ ($\delta = d/n$), any generator assignment $v : \mathrm{Fin}\,n \to \mathbb{F}_2^k$ satisfying all linear relations of $A$, and any bi-additive commutator pairing $\omega : \mathbb{F}_2^k \times \mathbb{F}_2^k \to \mathbb{F}_2$ (arising from any 2-step nilpotent central extension $1 \to Z \to G' \to \mathbb{F}_2^k \to 1$):

- **`nilpotent_blocking_delta_sq`:** Either $\omega(v_i, v_j) = 0$ for all $i, j$ (the lift is already abelian, hence covered by Theorem A), or

$$
d^2 \le \sum_{j=1}^n |\{i \in [n] : \omega(v_i, v_j) = 1\}| \implies \varepsilon_{\mathrm{comm}} \ge \delta^2.
$$

  Thus, every linear code with linear distance $\delta > 0$ completely blocks extraspecial / 2-step nilpotent counterexamples.

### Remaining Obstruction

Extending Theorem A from exact commuting involutions $\mathrm{Hom}(\mathbb F_2^n, \mathrm{Sym}(N))$ to arbitrary **non-commuting** maps $f : S \to \mathrm{Sym}(N)$ with small $\varepsilon_{\mathrm{ord}}, \varepsilon_{\mathrm{comm}}, \varepsilon_{\mathrm{lin}}$ for Reed–Muller codes or asymptotically good LTCs remains open (and would resolve Problem 6.8, Efficient stability in permutations).

---

## 3. Formal Verification & Independent Audit

### Standalone Lean 4 (`v4.36.0`, `Init`-only)

- **File:** `Form20210.lean` (2,195 lines, zero external imports, zero custom axioms, zero warnings, exit code `0`).
- **Exact `#print axioms` output:**

```text
'Form20210.er_order_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.er_comm_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.er_flexible_dist_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.nilpotent_blocking_delta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.orbit_syndrome_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.small_defect_exact_rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.ltc_strict_permutation_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form20210.ltc_multiorbit_strict_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification

- **File:** `verify_all.py` (stdlib-only, exact `Fraction` arithmetic).
- Verified Theorem A (exact syndrome identity, linear nearest-codeword rounding, and strict stability bound) across 180 random orbit actions on Repetition $[5,1,5]$, Hamming $[7,4,3]$, and Hadamard $[7,3,4]$; verified Theorem B1 on $E_r$ for $r = 1, 2, 3, 4$ ($N = 8, 32, 128, 512$); verified Theorem B2 exhaustively across all nonzero alternating forms on Hadamard $[7,3,4]$.
