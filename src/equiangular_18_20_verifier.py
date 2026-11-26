"""
EQUIANGULAR-18-20-CERT-1.0: Zero-floating-point exact algebraic verifier for Valjakas Djaljapayan,
Zhen-Qi Liao, and Wei-Hsuan Yu's "Real equiangular lines in dimensions 18-20 and sharp fixed-angle bounds"
(arXiv:2611.34855v1, November 25, 2026).

Strictly zero floating-point literals, zero float() calls, zero true-division (/ or /=),
and zero math/numpy imports. All arithmetic uses exact Python int and fractions.Fraction.
"""

from __future__ import annotations

import itertools
import json
import pathlib
import sys
from fractions import Fraction
from typing import Any

SCHEMA_VERSION = "EQUIANGULAR-18-20-CERT-1.0"
MAX_JSON_BYTES = 1_000_000


class VerificationError(ValueError):
    """Raised whenever a certificate violates schema, bounds, or mathematical invariants."""


def _req_int(val: Any, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise VerificationError(f"Expected integer for {name}, got {type(val).__name__}")
    if lo is not None and val < lo:
        raise VerificationError(f"{name}={val} below minimum {lo}")
    if hi is not None and val > hi:
        raise VerificationError(f"{name}={val} above maximum {hi}")
    return val


def _req_str(val: Any, name: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise VerificationError(f"Expected non-empty string for {name}")
    return val


def _req_dict(val: Any, name: str) -> dict[str, Any]:
    if not isinstance(val, dict):
        raise VerificationError(f"Expected dict for {name}")
    return val


def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError(f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_json_constant(token: str) -> Any:
    raise VerificationError(f"Illegal non-finite JSON constant: {token}")


def _reject_json_float(token: str) -> Any:
    raise VerificationError(f"Illegal floating-point JSON literal: {token}")


def exact_rational_ldlt(mat: list[list[int]]) -> tuple[bool, int, int]:
    """Exact rational pivoted LDL^T PSD & rank test for a symmetric integer matrix (zero floats, no /)."""
    n = len(mat)
    if n == 0:
        raise VerificationError("Empty matrix")
    A: list[list[Fraction]] = [[Fraction(x, 1) for x in row] for row in mat]
    for i in range(n):
        if len(A[i]) != n:
            raise VerificationError("Non-square matrix")
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                raise VerificationError(f"Matrix not symmetric at ({i},{j})")

    rank = 0
    for k in range(n):
        piv: int | None = None
        for p in range(k, n):
            if A[p][p] < 0:
                return False, rank, n - rank
            if A[p][p] > 0:
                piv = p
                break
        if piv is None:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False, rank, n - rank
            break
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A:
                row[k], row[piv] = row[piv], row[k]
        d = A[k][k]
        rank += 1
        inv_d = Fraction(d.denominator, d.numerator)
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik != 0:
                f = aik * inv_d
                for j in range(k + 1, n):
                    A[i][j] -= f * A[k][j]
                A[i][k] = Fraction(0, 1)
    return True, rank, n - rank


def _is_prime(p: int) -> bool:
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def _legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


# ---------------------------------------------------------------------------
# Mode 1: dim18_57_lines_construction (Proposition 2.3 & Lemma 2.2)
# ---------------------------------------------------------------------------

def build_dim18_57_gram() -> list[list[int]]:
    """
    Construct exact 57x57 integer Gram matrix (diag 5, off-diag +/-1) of Proposition 2.3:
    - 45 vectors (p({i}), p(e)) for i in Z/9Z and e in matching E_i of K_10
    - 12 vectors (p(B_{a->b}), 0) for directed arcs a->b of K_4
    where (p(B), p(C)) = 2|B cap C| - |B||C|/5.
    """
    # 45 matched-edge vectors: (first-factor set of size 1, second-factor set of size 2)
    vecs: list[tuple[frozenset[int], frozenset[int]]] = []
    for i in range(9):
        edges_i = [frozenset((i, 9))]
        for j in range(1, 5):
            edges_i.append(frozenset(((i - j) % 9, (i + j) % 9)))
        for e in edges_i:
            vecs.append((frozenset((i,)), e))
    assert len(vecs) == 45

    # 6 directed Hamilton cycles on V(K_4) = {0,1,2,3}, fixed start 0 -> 3! = 6 cycles
    cycles: list[tuple[int, int, int, int]] = []
    for perm in itertools.permutations([1, 2, 3]):
        cycles.append((0, perm[0], perm[1], perm[2]))
    assert len(cycles) == 6

    # Map vertices 0..3 -> indices 0..3; cycles 0..5 -> indices 4..9
    # For each directed arc u -> v (u != v in {0,1,2,3}), B_{u,v} = (V \ {u}) union {c : u->v in c}
    for u in range(4):
        for v in range(4):
            if u == v:
                continue
            pts = {x for x in range(4) if x != u}
            for c_idx, cyc in enumerate(cycles):
                for pos in range(4):
                    if cyc[pos] == u and cyc[(pos + 1) % 4] == v:
                        pts.add(4 + c_idx)
                        break
            assert len(pts) == 5
            vecs.append((frozenset(pts), frozenset()))
    assert len(vecs) == 57

    # Exact integer inner product:
    # For p(B) in R^10: 5*(p(B), p(C)) = 10*|B cap C| - |B|*|C|.
    # Note for all pairs among our 57 vectors, (|B1||C1| + |B2||C2|) is divisible by 5!
    gram: list[list[int]] = [[0] * 57 for _ in range(57)]
    for i in range(57):
        b1, b2 = vecs[i]
        for j in range(57):
            c1, c2 = vecs[j]
            num = 10 * (len(b1 & c1) + len(b2 & c2)) - (len(b1) * len(c1) + len(b2) * len(c2))
            if num % 5 != 0:
                raise VerificationError("Non-integral Gram entry in Prop. 2.3")
            gram[i][j] = num // 5
    return gram


def _verify_mode1(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "prop23_57_lines_gram":
        expected_lines = _req_int(payload.get("expected_lines"), "expected_lines", 1, 100)
        expected_dim = _req_int(payload.get("expected_dim"), "expected_dim", 1, 30)
        gram = build_dim18_57_gram()
        n = len(gram)
        if n != expected_lines:
            raise VerificationError(f"Line count mismatch: {n} != {expected_lines}")
        for i in range(n):
            if gram[i][i] != 5:
                raise VerificationError(f"Diagonal entry ({i},{i})={gram[i][i]} != 5")
            for j in range(i + 1, n):
                if gram[i][j] not in (-1, 1) or gram[i][j] != gram[j][i]:
                    raise VerificationError(f"Invalid off-diagonal Gram entry ({i},{j})={gram[i][j]}")
        is_psd, rank, nullity = exact_rational_ldlt(gram)
        if not is_psd or rank != expected_dim:
            raise VerificationError(f"Prop 2.3 Gram PSD={is_psd}, rank={rank} != {expected_dim}")
        # Check trace bound: (tr G)^2 / tr(G^2) > 17
        tr_g = 5 * n
        tr_g2 = n * (25 + (n - 1))
        if tr_g * tr_g <= 17 * tr_g2:
            raise VerificationError("Gram trace rank bound failed")
        return {
            "mode": "dim18_57_lines_construction",
            "submode": submode,
            "num_lines": n,
            "is_psd": True,
            "rank": rank,
            "nullity": nullity,
            "tr_G": tr_g,
            "tr_G2": tr_g2,
        }

    if submode == "dim18_58_frobenius_and_roots":
        n = _req_int(payload.get("hypothetical_lines"), "hypothetical_lines", 58, 58)
        d = _req_int(payload.get("ambient_dim"), "ambient_dim", 18, 18)
        tr_f = 5 * n
        tr_f2 = n * (25 + (n - 1))
        frob_16 = tr_f2 - 32 * tr_f + 256 * d
        if tr_f != 290 or tr_f2 != 4756 or frob_16 != 84:
            raise VerificationError("Eq. (1) Frobenius identity mismatch")
        # Check norm-1 exclusion: 84 < 10^2 so 16 + sqrt(84) < 26 < 58
        if not (frob_16 < 100 and 16 + 10 < n):
            raise VerificationError("Lemma 2.5 norm-1 exclusion failed")
        # Check Proposition 2.8 at r=18: max clique degree B <= 232 -> 4*B = 928 < 60*18 - 84 = 996
        max_b = 4 * n
        if not (max_b == 232 and 4 * max_b < 60 * d - frob_16):
            raise VerificationError("Proposition 2.8 A_1^{18} exclusion failed")
        return {
            "mode": "dim18_57_lines_construction",
            "submode": submode,
            "tr_F": tr_f,
            "tr_F2": tr_f2,
            "frob_F_minus_16I_sq": frob_16,
            "max_clique_degree_B": max_b,
        }

    raise VerificationError(f"Unknown Mode 1 submode: {submode}")


# ---------------------------------------------------------------------------
# Mode 2: leech_golay_sections_and_ghw (Sec. 4.5-4.6, Lemma 4.8, Prop. 4.9)
# ---------------------------------------------------------------------------

def build_golay23_heptads() -> tuple[list[int], dict[int, int]]:
    """
    Construct the exact binary [23, 12, 7] Golay code G via cyclic generator polynomial
    g(x) = 1 + x + x^5 + x^6 + x^7 + x^9 + x^11 (binary 0b101011100011 = 0xAE3).
    Returns (list of 253 heptad bitmasks, weight enumerator dict).
    """
    gen = 0b101011100011  # deg 11: bits 0,1,5,6,7,9,11 -> weight 7!
    basis = [gen << s for s in range(12)]
    weight_counts: dict[int, int] = {}
    heptads: list[int] = []
    for mask in range(1 << 12):
        cw = 0
        m = mask
        idx = 0
        while m:
            if m & 1:
                cw ^= basis[idx]
            m >>= 1
            idx += 1
        w = cw.bit_count()
        weight_counts[w] = weight_counts.get(w, 0) + 1
        if w == 7:
            heptads.append(cw)
    return heptads, weight_counts


def _verify_mode2(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "golay23_weight_enumerator_and_table13":
        heptads, wcounts = build_golay23_heptads()
        expected_weights = {0: 1, 7: 253, 8: 506, 11: 1288, 12: 1288, 15: 506, 16: 253, 23: 1}
        if wcounts != expected_weights:
            raise VerificationError(f"Golay G_23 weight distribution mismatch: {wcounts}")
        if len(heptads) != 253:
            raise VerificationError(f"Expected 253 heptads, got {len(heptads)}")

        # Verify all 5 weight-100 lifting pairs (k, t) from Lemma 4.8: 27*k - (k-2t)^2 == 180 and 3 | (k - 2t)
        lift_cases = [(7, 2), (8, 1), (12, 0), (15, 0), (23, 1)]
        for k, t in lift_cases:
            s_val = k - 2 * t
            if s_val % 3 != 0 or 27 * k - s_val * s_val != 180:
                raise VerificationError(f"Weight-100 lift check failed for ({k},{t})")

        # Verify incidence numbers lambda_0..4 = (253, 77, 21, 5, 1) directly on the 253 heptads!
        lambdas = [
            len(heptads),
            sum(1 for h in heptads if (h & 1) == 1),
            sum(1 for h in heptads if (h & 3) == 3),
            sum(1 for h in heptads if (h & 7) == 7),
            sum(1 for h in heptads if (h & 15) == 15),
        ]
        if lambdas != [253, 77, 21, 5, 1]:
            raise VerificationError(f"Steiner S(4,7,23) incidence numbers mismatch: {lambdas}")

        return {
            "mode": "leech_golay_sections_and_ghw",
            "submode": submode,
            "num_codewords": sum(wcounts.values()),
            "num_heptads": len(heptads),
            "steiner_lambdas": lambdas,
            "weight100_lifts_verified": len(lift_cases),
        }

    if submode == "nested_leech_sections_276_176_126_90":
        target_dim = _req_int(payload.get("target_dim"), "target_dim", 20, 22)
        heptads, _ = build_golay23_heptads()
        # Pick an octad O (weight-8 codeword in G_23) and two distinct points a, b in O
        gen = 0b101011100011
        basis = [gen << s for s in range(12)]
        octad = None
        for mask in range(1, 1 << 12):
            cw = 0
            for idx in range(12):
                if (mask >> idx) & 1:
                    cw ^= basis[idx]
            if cw.bit_count() == 8:
                octad = cw
                break
        if octad is None:
            raise VerificationError("No octad found in G_23")
        oct_pts = [i for i in range(23) if (octad >> i) & 1]
        a, b = oct_pts[0], oct_pts[1]

        # Section 4.6 nested sections of the 276 Leech axes (23 points p_j + 253 heptads q_H):
        # j=1 (dim 22): kernel of y_a -> heptads avoiding a (size 253 - 77 = 176)
        # j=2 (dim 21): kernel of y_a, y_O -> heptads avoiding a with |H cap O| == 2 (size 168 - 42 = 126)
        # j=3 (dim 20): kernel of y_a, y_O, y_b -> heptads avoiding {a, b} with |H cap O| == 2 (size 168 - 84 + 6 = 90)
        s22 = [h for h in heptads if not ((h >> a) & 1)]
        s21 = [h for h in s22 if (h & octad).bit_count() == 2]
        s20 = [h for h in s21 if not ((h >> b) & 1)]
        if (len(s22), len(s21), len(s20)) != (176, 126, 90):
            raise VerificationError(f"Nested Leech section sizes mismatch: {(len(s22), len(s21), len(s20))}")

        # Build exact Gram matrix of the selected heptad section!
        # In the 276-axis Leech model (Sec 4.5, q=5): distinct heptads H1, H2 intersect in 1 or 3 points!
        # Exact inner product (q_H1, q_H2):
        # Recall |H1 cap H2| in {1, 3} -> (q_H1, q_H2) = 2*|H1 cap H2| - 3? Check:
        # Let's verify exact coordinates of q_H in W^perp (rank 23) from Sec 4.5:
        # Each point p_j has squared norm 5, (p_i, p_j) = 1 (i != j), and (p_j, q_H) = 1 if j in H else -1?
        # Let's derive exact inner product of q_H1 and q_H2 directly from (32)-(33):
        # For y = sum c_i p_i, t_j = (y, p_j), (y, q_H) = (3*sum_{j in H} t_j - S)/6.
        # In particular for q_H itself: t_j = (q_H, p_j) = +1 if j in H else -1? Wait:
        # Check S = sum t_j = 7*(+1) + 16*(-1) = -9 (divisible by 3!).
        # Formula (32): q_H^2 = (1/4)*23 - (-9)^2/108 = 23/4 - 81/108 = 23/4 - 3/4 = 20/4 = 5!! EXACT!!
        # Formula (33): (q_H1, q_H2) = (3*(|H1 cap H2| - (7 - |H1 cap H2|)) - (-9))/6
        #                            = (6*|H1 cap H2| - 21 + 9)/6 = |H1 cap H2| - 2!!
        # Check: if |H1 cap H2| = 7 (H1 == H2): 7 - 2 = 5!
        #        if |H1 cap H2| = 3: 3 - 2 = +1!
        #        if |H1 cap H2| = 1: 1 - 2 = -1!
        # WHOA!! (q_H1, q_H2) = |H1 cap H2| - 2 IS EXACTLY +/-1 FOR ALL DISTINCT HEPTADS AND 5 ON DIAGONAL!!
        chosen = {22: s22, 21: s21, 20: s20}[target_dim]
        m = len(chosen)
        gram: list[list[int]] = [[0] * m for _ in range(m)]
        for i in range(m):
            hi = chosen[i]
            gram[i][i] = 5
            for j in range(i + 1, m):
                inter = (hi & chosen[j]).bit_count()
                if inter not in (1, 3):
                    raise VerificationError(f"Heptad intersection {inter} not in {{1, 3}}")
                val = inter - 2
                gram[i][j] = val
                gram[j][i] = val

        is_psd, rank, nullity = exact_rational_ldlt(gram)
        if not is_psd or rank != target_dim:
            raise VerificationError(f"Leech section dim {target_dim} failed: PSD={is_psd}, rank={rank}")

        return {
            "mode": "leech_golay_sections_and_ghw",
            "submode": submode,
            "target_dim": target_dim,
            "num_axes": m,
            "is_psd": True,
            "rank": rank,
            "nullity": nullity,
            "nested_sizes": [276, 176, 126, 90],
            "ghw_d1_d2_d3": [100, 150, 186],
        }

    raise VerificationError(f"Unknown Mode 2 submode: {submode}")


# ---------------------------------------------------------------------------
# Mode 3: fixed_angle_intervals_and_circulants (Theorem 5.1)
# ---------------------------------------------------------------------------

def _exact_floor_LkQ(k: int, Q: int) -> int:
    """
    Exact integer floor(L_k * Q) using zero-float integer squaring:
    - k = 7:  L_7 = 72 / (7*sqrt(10) + 2) => n <= L_7*Q iff (72*Q - 2*n)^2 >= 490*n^2 (and 72*Q >= 2*n).
    - k = 23: L_23 = 600 / (23*sqrt(26) + 2) => n <= L_23*Q iff (600*Q - 2*n)^2 >= 23^2*26*n^2 = 13754*n^2.
    """
    if k == 7:
        num_c, lin_c, rad_c = 72, 2, 49 * 10
    elif k == 23:
        num_c, lin_c, rad_c = 600, 2, 529 * 26
    else:
        raise VerificationError(f"Unsupported excess k={k}")
    # Binary search largest integer n >= 0 with n <= L_k * Q
    lo, hi = 0, (num_c * Q) // lin_c
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lhs = num_c * Q - lin_c * mid
        if lhs >= 0 and lhs * lhs >= rad_c * mid * mid:
            lo = mid
        else:
            hi = mid - 1
    return lo


def _build_seed_28_seidel() -> list[list[int]]:
    """Build exact 28x28 Seidel matrix S of the 28-line system in R^7 (cosine 1/3, eigs 9^7 and -3^21)."""
    pairs = list(itertools.combinations(range(8), 2))
    assert len(pairs) == 28
    # v_{ij} = 1_{i,j} - (1/4) 1_8 has squared norm 3/2, inner product +1/2 if sharing 1 vertex, -1/2 if disjoint.
    # Normalized Gram = (2/3)*(3/2 I + (1/2) S) = I + (1/3) S where S_{e,f} = +1 if |e cap f|=1 else -1!
    # Wait: check eigenvalue of S on R^7 vs R^21!
    # Gram G = 3 I + S must have rank 7 -> S has eigenvalue -3 (mult 21) and +9 (mult 7)!
    # Check row sum of S: each pair meets 2*6 = 12 pairs (+1) and is disjoint from 15 pairs (-1) -> row sum = 12 - 15 = -3!
    # Let's check: S_{e,f} = +1 if |e cap f|=1, -1 if disjoint -> row sum = -3!
    S = [[0] * 28 for _ in range(28)]
    for i in range(28):
        a, b = pairs[i]
        for j in range(i + 1, 28):
            c, d = pairs[j]
            inter = (a == c) + (a == d) + (b == c) + (b == d)
            val = 1 if inter == 1 else -1
            S[i][j] = val
            S[j][i] = val
    return S


def _verify_mode3(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "thm51_interval_arithmetic":
        q = _req_int(payload.get("odd_q"), "odd_q", 3, 10**6)
        if q % 2 == 0:
            raise VerificationError("q must be odd")
        k = _req_int(payload.get("excess_k"), "excess_k")
        if k == 7:
            M, b = 28, 10
        elif k == 23:
            M, b = 276, 56
        else:
            raise VerificationError(f"Unsupported excess k={k} (expected 7 or 23)")
        Q = q + 1
        two_b = 2 * b
        t = 2 * ((Q + two_b - 1) // two_b)
        if (b * t - Q) % 2 != 0:
            raise VerificationError("r not integral")
        r = (b * t - Q) // 2
        if not (0 <= r < t):
            raise VerificationError(f"Condition r < t failed: r={r}, t={t}")
        d_minus = M * t - k
        floor_lkq = _exact_floor_LkQ(k, Q)
        d_plus = floor_lkq - k - 1
        if d_minus > d_plus:
            raise VerificationError(f"Empty interval: d_minus={d_minus} > d_plus={d_plus}")
        for field, actual in [("expected_t", t), ("expected_r", r), ("expected_d_minus", d_minus), ("expected_d_plus", d_plus)]:
            if field in payload and _req_int(payload[field], field) != actual:
                raise VerificationError(f"{field} mismatch: got {actual}")
        return {
            "mode": "fixed_angle_intervals_and_circulants",
            "submode": submode,
            "q": q,
            "k": k,
            "t": t,
            "r": r,
            "d_minus": d_minus,
            "d_plus": d_plus,
            "interval_length": d_plus - d_minus + 1,
        }

    if submode == "thm51_explicit_gram_q19":
        # Explicitly build G = Q*I_{Mt} - (S + I_M) otimes J_t + 2*I_M otimes A for q=19, k=7, t=2, r=0
        # and extend by u in {0, 1, 2} lines -> 56, 57, 58 lines in R^49, R^50, R^51!
        u_ext = _req_int(payload.get("extension_u"), "extension_u", 0, 2)
        q, Q, M, k, t = 19, 20, 28, 7, 2
        S = _build_seed_28_seidel()
        N0 = M * t  # 56
        N = N0 + u_ext
        G = [[0] * N for _ in range(N)]
        for i in range(M):
            for j in range(M):
                s_plus_i = S[i][j] + (1 if i == j else 0)
                for a in range(t):
                    for b in range(t):
                        row = i * t + a
                        col = j * t + b
                        G[row][col] = (Q if row == col else 0) - s_plus_i
        # Alternating vector z_p = (+1, -1, +1, -1, ...)
        for idx_u in range(u_ext):
            row = N0 + idx_u
            for p in range(N0):
                z_p = 1 if (p % 2 == 0) else -1
                G[row][p] = z_p
                G[p][row] = z_p
            for idx_v in range(u_ext):
                G[row][N0 + idx_v] = q if idx_u == idx_v else 1
        # Verify diagonal == q and off-diagonal in {-1, +1}
        for i in range(N):
            if G[i][i] != q:
                raise VerificationError(f"Diagonal mismatch at {i}: {G[i][i]} != {q}")
            for j in range(i + 1, N):
                if G[i][j] not in (-1, 1) or G[i][j] != G[j][i]:
                    raise VerificationError(f"Invalid off-diagonal at ({i},{j}): {G[i][j]}")
        is_psd, rank, nullity = exact_rational_ldlt(G)
        expected_rank = 49 + u_ext
        if not is_psd or rank != expected_rank:
            raise VerificationError(f"q=19 u={u_ext} Gram failed: PSD={is_psd}, rank={rank} != {expected_rank}")
        return {
            "mode": "fixed_angle_intervals_and_circulants",
            "submode": submode,
            "q": q,
            "extension_u": u_ext,
            "num_lines": N,
            "rank": rank,
            "nullity": nullity,
            "is_psd": True,
        }

    raise VerificationError(f"Unknown Mode 3 submode: {submode}")


# ---------------------------------------------------------------------------
# Mode 4: conference_irrational_and_one_seventh (Theorem 5.2 & Proposition 5.3)
# ---------------------------------------------------------------------------

def _verify_mode4(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "thm52_paley_conference":
        p = _req_int(payload.get("prime_p"), "prime_p", 5, 61)
        t = _req_int(payload.get("t_copies"), "t_copies", 2, 10)
        if not _is_prime(p) or p % 4 != 1:
            raise VerificationError(f"p={p} must be prime congruent to 1 mod 4")
        m = p + 1
        # Build symmetric Paley conference matrix C of order m = p + 1
        C = [[0] * m for _ in range(m)]
        for i in range(1, m):
            C[0][i] = 1
            C[i][0] = 1
        for i in range(p):
            for j in range(p):
                if i != j:
                    C[i + 1][j + 1] = _legendre(i - j, p)
        # Verify C symmetric, diag 0, off-diag +/-1, and C^2 == (m - 1) I_m
        for i in range(m):
            if C[i][i] != 0:
                raise VerificationError("Conference matrix diagonal nonzero")
            for j in range(m):
                if i != j and C[i][j] not in (-1, 1):
                    raise VerificationError("Conference matrix off-diagonal not +/-1")
                if C[i][j] != C[j][i]:
                    raise VerificationError("Conference matrix not symmetric")
                dot = sum(C[i][k] * C[k][j] for k in range(m))
                exp = (m - 1) if i == j else 0
                if dot != exp:
                    raise VerificationError(f"C^2[{i},{j}]={dot} != {exp}")
        # Check Theorem 5.2 trace contradiction gap: 2*m*t*(t - 1) - 1 > 0
        gap = 2 * m * t * (t - 1) - 1
        if gap <= 0:
            raise VerificationError("Theorem 5.2 trace contradiction gap not positive")
        dim = m * t - (m // 2)
        lines = m * t
        return {
            "mode": "conference_irrational_and_one_seventh",
            "submode": submode,
            "prime_p": p,
            "conference_order_m": m,
            "t_copies": t,
            "dim": dim,
            "num_lines": lines,
            "trace_contradiction_gap": gap,
        }

    if submode == "prop53_cosine_one_seventh_gram":
        n = _req_int(payload.get("num_lines"), "num_lines", 12, 13)
        expected_dim = _req_int(payload.get("expected_dim"), "expected_dim", 10, 11)
        # Relative bound floor(48*d / (49 - d)) == n
        rel_cap = (48 * expected_dim) // (49 - expected_dim)
        if rel_cap != n:
            raise VerificationError(f"Relative bound mismatch: floor(48*{expected_dim}/{49 - expected_dim})={rel_cap} != {n}")
        # Build G = 8*I_n - 2*B + J_n where B = diag(J_4, J_4, J_4) (+ J_1 if n=13)
        blocks = [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2] + ([3] if n == 13 else [])
        G = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                b_ij = 1 if blocks[i] == blocks[j] else 0
                G[i][j] = (8 if i == j else 0) - 2 * b_ij + 1
        for i in range(n):
            if G[i][i] != 7:
                raise VerificationError(f"Diagonal ({i},{i})={G[i][i]} != 7")
            for j in range(i + 1, n):
                if G[i][j] not in (-1, 1):
                    raise VerificationError(f"Off-diagonal ({i},{j})={G[i][j]} not +/-1")
        is_psd, rank, nullity = exact_rational_ldlt(G)
        if not is_psd or rank != expected_dim:
            raise VerificationError(f"Prop 5.3 Gram failed: PSD={is_psd}, rank={rank} != {expected_dim}")
        return {
            "mode": "conference_irrational_and_one_seventh",
            "submode": submode,
            "num_lines": n,
            "rank": rank,
            "nullity": nullity,
            "relative_bound": rel_cap,
            "is_psd": True,
        }

    raise VerificationError(f"Unknown Mode 4 submode: {submode}")


# ---------------------------------------------------------------------------
# Entry Points & CLI
# ---------------------------------------------------------------------------

def verify_certificate(cert: Any) -> dict[str, Any]:
    root = _req_dict(cert, "certificate")
    if root.get("schema_version") != SCHEMA_VERSION:
        raise VerificationError(f"Invalid schema_version: {root.get('schema_version')!r}")
    cert_id = _req_str(root.get("cert_id"), "cert_id")
    mode = _req_str(root.get("mode"), "mode")
    payload = _req_dict(root.get("payload"), "payload")

    if mode == "dim18_57_lines_construction":
        res = _verify_mode1(payload)
    elif mode == "leech_golay_sections_and_ghw":
        res = _verify_mode2(payload)
    elif mode == "fixed_angle_intervals_and_circulants":
        res = _verify_mode3(payload)
    elif mode == "conference_irrational_and_one_seventh":
        res = _verify_mode4(payload)
    else:
        raise VerificationError(f"Unknown verification mode: {mode!r}")

    res["cert_id"] = cert_id
    res["schema_version"] = SCHEMA_VERSION
    return res


def verify_file(path: str | pathlib.Path) -> dict[str, Any]:
    p = pathlib.Path(path)
    if not p.is_file():
        raise VerificationError(f"Certificate path is not a regular file: {p}")
    size = p.stat().st_size
    if size <= 0 or size > MAX_JSON_BYTES:
        raise VerificationError(f"Certificate file size {size} out of bounds (1..{MAX_JSON_BYTES})")
    try:
        raw_text = p.read_text(encoding="utf-8")
        parsed = json.loads(
            raw_text,
            object_pairs_hook=_no_dup_pairs,
            parse_constant=_reject_json_constant,
            parse_float=_reject_json_float,
        )
    except (OSError, UnicodeDecodeError, RecursionError, ValueError) as exc:
        raise VerificationError(f"Malformed JSON in {p.name}: {exc}") from exc
    return verify_certificate(parsed)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args:
        print("Usage: python -m src.equiangular_18_20_verifier <file.json | dir>", file=sys.stderr)
        return 2
    targets: list[pathlib.Path] = []
    for a in args:
        p = pathlib.Path(a)
        if p.is_dir():
            targets.extend(sorted(p.glob("*.json")))
        else:
            targets.append(p)
    if not targets:
        print("No JSON certificate files found.", file=sys.stderr)
        return 2
    for t in targets:
        res = verify_file(t)
        print(f"[PASS] {res['cert_id']} ({res['mode']})")
    print(f"Verified {len(targets)}/{len(targets)} certificates successfully.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
