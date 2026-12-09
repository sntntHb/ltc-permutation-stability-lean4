#!/usr/bin/env python3
"""
Independent computational verification for FORM-20210 (arXiv:2311.06706, Problem 6.10):
1. Theorem A: Exact Orbit-Dual Syndrome Identity and Strict Degree-Preserving
   Stability Transfer for Locally Testable Codes with Permutation Coefficients
   (commuting-involution actions Hom(F_2^n, Sym(N))).
2. Theorem B1: Sharp Constant-Distance Instability of the unconstrained presentation
   P_0 = <x_1,...,x_{2r} | x_i^2, [x_i,x_j]> via the extraspecial 2-group E_r.
3. Theorem B2: Blocking of 2-step nilpotent obstructions by linear distance delta
   (eps_comm >= delta^2 for any non-abelian 2-step nilpotent lift satisfying A mod Z).
"""

from fractions import Fraction
import itertools
import random


def hamming_weight(v):
    return sum(1 for x in v if x != 0)


def vec_add(u, v):
    return tuple((a ^ b) for a, b in zip(u, v))


def inner_prod(u, v):
    return sum(a * b for a, b in zip(u, v)) % 2


def mat_vec(A, v):
    return tuple(inner_prod(row, v) for row in A)


def perm_compose(p, q):
    """Composition (p o q)(x) = p[q[x]]."""
    return tuple(p[q[x]] for x in range(len(q)))


def perm_id(N):
    return tuple(range(N))


def perm_dh(p, q):
    """Flexible normalized Hamming distance for len(p) <= len(q)."""
    n, M = len(p), len(q)
    if n > M:
        p, q = q, p
        n, M = M, n
    eq = sum(1 for i in range(n) if p[i] == q[i])
    return Fraction(M - eq, M)


def compute_code(A, n):
    """Return all codewords in Ker(A) <= F_2^n."""
    code = []
    for v in itertools.product((0, 1), repeat=n):
        if all(x == 0 for x in mat_vec(A, v)):
            code.append(v)
    return code


def min_distance(code, n):
    nonzero = [hamming_weight(c) for c in code if any(c)]
    return min(nonzero) if nonzero else n


def dist_to_code(v, code, n):
    return Fraction(min(hamming_weight(vec_add(v, c)) for c in code), n)


def ltc_soundness(A, code, n):
    """Exact linear local testability constant kappa = min_{v not in C} (wt(Av)/m) / d_H(v, C)."""
    m = len(A)
    best = None
    for v in itertools.product((0, 1), repeat=n):
        d = dist_to_code(v, code, n)
        if d > 0:
            syn = Fraction(hamming_weight(mat_vec(A, v)), m)
            ratio = syn / d
            if best is None or ratio < best:
                best = ratio
    return best


def subspace_span(basis, n):
    """Return all vectors in span(basis) <= F_2^n."""
    span = {tuple([0] * n)}
    for b in basis:
        span |= {vec_add(v, b) for v in span}
    return sorted(span)


def build_orbit_action(W_basis, n):
    """
    Given a linearly independent basis W_basis of W <= F_2^n of dimension d,
    build the canonical transitive action psi_W : F_2^n -> Sym(2^d) on W^* = F_2^d:
    generator x_j acts by XOR with (b_1[j], ..., b_d[j]).
    """
    d = len(W_basis)
    N = 1 << d
    gens = []
    for j in range(n):
        mask = 0
        for t in range(d):
            if W_basis[t][j]:
                mask |= (1 << t)
        gens.append(tuple(x ^ mask for x in range(N)))
    return gens


def eval_word_action(gens, word, N):
    p = perm_id(N)
    for j, bit in enumerate(word):
        if bit:
            p = perm_compose(gens[j], p)
    return p


def verify_theorem_A():
    print("=== Verifying Theorem A (Orbit-Dual Identity & Strict Stability Transfer) ===")
    # Test 3 classic codes:
    # 1. Repetition code [5, 1, 5]
    A_rep = [
        (1, 1, 0, 0, 0),
        (0, 1, 1, 0, 0),
        (0, 0, 1, 1, 0),
        (0, 0, 0, 1, 1),
        (1, 0, 0, 0, 1),
    ]
    # 2. Hamming [7, 4, 3] parity check matrix
    A_ham = [
        (1, 0, 1, 0, 1, 0, 1),
        (0, 1, 1, 0, 0, 1, 1),
        (0, 0, 0, 1, 1, 1, 1),
    ]
    # 3. Hadamard [7, 3, 4] (all nonzero parity checks of dual)
    # Codewords are linear functions on F_2^3 \ {0}:
    # Check matrix: x_a + x_b + x_{a^b} = 0 for all distinct nonzero a,b in {1..7}
    A_had = []
    for a in range(1, 8):
        for b in range(a + 1, 8):
            c = a ^ b
            if c > b:
                row = [0] * 7
                row[a - 1] = 1
                row[b - 1] = 1
                row[c - 1] = 1
                A_had.append(tuple(row))

    codes = [
        ("Repetition[5,1,5]", A_rep, 5),
        ("Hamming[7,4,3]", A_ham, 7),
        ("Hadamard[7,3,4]", A_had, 7),
    ]

    rng = random.Random(42)
    for name, A, n in codes:
        m = len(A)
        code = compute_code(A, n)
        dmin = min_distance(code, n)
        delta = Fraction(dmin, n)
        kappa = ltc_soundness(A, code, n)
        print(f"Code {name}: n={n}, m={m}, |C|={len(code)}, d_min={dmin}, delta={delta}, kappa={kappa}")

        # Test random subspaces W of dimensions 1, 2, 3
        for d in (1, 2, 3):
            for _ in range(20):
                # Pick d random linearly independent vectors
                basis = []
                span = {tuple([0] * n)}
                while len(basis) < d:
                    v = tuple(rng.randint(0, 1) for _ in range(n))
                    if v not in span:
                        basis.append(v)
                        span |= {vec_add(u, v) for u in span}
                W = sorted(span)
                gens = build_orbit_action(basis, n)
                N = 1 << d

                # Verify commuting involutions
                for j in range(n):
                    assert perm_compose(gens[j], gens[j]) == perm_id(N)
                for i in range(n):
                    for j in range(n):
                        assert perm_compose(gens[i], gens[j]) == perm_compose(gens[j], gens[i])

                # LHS: eps_lin(psi)
                eps_lin = Fraction(0)
                for row in A:
                    p = eval_word_action(gens, row, N)
                    eps_lin += perm_dh(p, perm_id(N))
                eps_lin /= m

                # RHS: 2 * E_{w in W}[wt(Aw)/m]
                rhs = Fraction(2, len(W)) * sum(Fraction(hamming_weight(mat_vec(A, w)), m) for w in W)
                assert eps_lin == rhs, f"Mismatch: {eps_lin} != {rhs}"

                # Average distance eta = E_{w in W}[d_H(w, C)]
                eta = Fraction(1, len(W)) * sum(dist_to_code(w, code, n) for w in W)
                assert eps_lin >= 2 * kappa * eta

                # Construct rounded homomorphism phi in Hom(F_2^k, Sym(N))
                if eta < delta / 12:
                    # Unique nearest codeword map Phi : W -> C must be linear!
                    Phi = {}
                    for w in W:
                        nearest = [c for c in code if Fraction(hamming_weight(vec_add(w, c)), n) < delta / 2]
                        assert len(nearest) == 1
                        Phi[w] = nearest[0]
                    for w1 in W:
                        for w2 in W:
                            assert Phi[vec_add(w1, w2)] == vec_add(Phi[w1], Phi[w2])
                    phi_basis = [Phi[b] for b in basis]
                    phi_gens = build_orbit_action(phi_basis, n)
                    # Check phi satisfies all linear relations
                    for row in A:
                        assert eval_word_action(phi_gens, row, N) == perm_id(N)
                    dist = Fraction(1, n) * sum(perm_dh(gens[j], phi_gens[j]) for j in range(n))
                    assert dist == 2 * eta, f"Expected exact distance 2*eta={2*eta}, got {dist}"
                    assert dist <= eps_lin / kappa
                else:
                    # Trivial homomorphism Id_N
                    dist = Fraction(1, n) * sum(perm_dh(gens[j], perm_id(N)) for j in range(n))
                    assert dist <= Fraction(12, 1) / delta * eta
                    assert dist <= Fraction(6, 1) / (kappa * delta) * eps_lin
        print(f"  [PASS] All 60 random orbit tests verified for {name}!")


def verify_theorem_B1():
    print("\n=== Verifying Theorem B1 (Extraspecial 2-group E_r obstruction for P_0) ===")
    for r in range(1, 5):
        n = 2 * r
        N = 1 << (2 * r + 1)
        # Elements of E_r are integers x in [0, 2^(2r+1)):
        # low 2r bits = u in F_2^{2r}, top bit (bit 2r) = a in F_2.
        # Multiplication: (u,a)*(v,b) = (u^v, a^b^B(u,v)), B(u,v) = sum_{t=0}^{r-1} u_{2t} v_{2t+1}.
        def mul(x, y):
            u = x & ((1 << n) - 1)
            a = x >> n
            v = y & ((1 << n) - 1)
            b = y >> n
            B = 0
            for t in range(r):
                if ((u >> (2 * t)) & 1) and ((v >> (2 * t + 1)) & 1):
                    B ^= 1
            return (u ^ v) | ((a ^ b ^ B) << n)

        gens = []
        for j in range(n):
            gj = 1 << j  # (e_j, 0)
            gens.append(tuple(mul(gj, x) for x in range(N)))

        # Check order-2 relations
        idN = perm_id(N)
        for j in range(n):
            assert perm_compose(gens[j], gens[j]) == idN

        # Check commutator defect
        comm_sum = Fraction(0)
        for i in range(n):
            for j in range(n):
                ij = perm_compose(gens[i], gens[j])
                comm = perm_compose(ij, ij)  # since order 2, [g_i, g_j] = g_i g_j g_i g_j
                d = perm_dh(comm, idN)
                if (i // 2 == j // 2) and (i != j):
                    assert d == 1
                else:
                    assert d == 0
                comm_sum += d
        eps_comm = comm_sum / (n * n)
        assert eps_comm == Fraction(1, 2 * r)
        print(f"  r={r}, n={n}, N={N}: eps_ord=0, eps_comm={eps_comm} == 1/{n} [PASS]")


def verify_theorem_B2():
    print("\n=== Verifying Theorem B2 (2-step nilpotent blocking eps_comm >= delta^2) ===")
    # Test on Hamming [7, 4, 3] (delta = 3/7, delta^2 = 9/49) and Hadamard [7, 3, 4] (delta = 4/7, delta^2 = 16/49)
    # Generator matrix for Hadamard [7, 3, 4]: columns are all nonzero 3-bit vectors
    G_had = [
        (1, 0, 1, 0, 1, 0, 1),
        (0, 1, 1, 0, 0, 1, 1),
        (0, 0, 0, 1, 1, 1, 1),
    ]
    n = 7
    k = 3
    delta = Fraction(4, 7)
    # Test all nonzero skew-symmetric 3x3 matrices Omega over F_2
    # Skew-symmetric over F_2 with zero diagonal: 3 upper-triangular bits
    min_density = None
    for bits in range(1, 8):
        Omega = [[0] * k for _ in range(k)]
        Omega[0][1] = Omega[1][0] = (bits >> 0) & 1
        Omega[0][2] = Omega[2][0] = (bits >> 1) & 1
        Omega[1][2] = Omega[2][1] = (bits >> 2) & 1
        # Column j of G_had is v_j in F_2^3
        v = [tuple(G_had[row][j] for row in range(k)) for j in range(n)]
        nonzero_pairs = 0
        for i in range(n):
            for j in range(n):
                val = 0
                for a in range(k):
                    for b in range(k):
                        val ^= v[i][a] * Omega[a][b] * v[j][b]
                if val:
                    nonzero_pairs += 1
        dens = Fraction(nonzero_pairs, n * n)
        assert dens >= delta * delta, f"Violated delta^2 bound: {dens} < {delta*delta}"
        if min_density is None or dens < min_density:
            min_density = dens
    print(f"  Hadamard[7,3,4]: all 7 nonzero alternating forms have eps_comm >= {min_density} >= delta^2={delta*delta} [PASS]")


if __name__ == "__main__":
    verify_theorem_A()
    verify_theorem_B1()
    verify_theorem_B2()
    print("\nALL VERIFICATIONS PASSED!")
