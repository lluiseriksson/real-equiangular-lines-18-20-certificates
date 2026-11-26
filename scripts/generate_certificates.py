"""Generate all 16 canonical JSON certificates (C01..C16) for EQUIANGULAR-18-20-CERT-1.0."""

from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.equiangular_18_20_verifier import SCHEMA_VERSION, verify_file

CERTS_DIR = ROOT / "certificates"
CERTS_DIR.mkdir(parents=True, exist_ok=True)


def _write(filename: str, cert_id: str, mode: str, payload: dict) -> pathlib.Path:
    doc = {"schema_version": SCHEMA_VERSION, "cert_id": cert_id, "mode": mode, "payload": payload}
    out = CERTS_DIR / filename
    out.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    return out


def main() -> int:
    written: list[pathlib.Path] = []

    # C01: Mode 1a — Prop 2.3 exact 57x57 Gram matrix in R^18 (rank 18, PSD, cosine 1/5)
    written.append(_write(
        "C01_dim18_57_lines_gram.json", "C01", "dim18_57_lines_construction",
        {"submode": "prop23_57_lines_gram", "expected_lines": 57, "expected_dim": 18},
    ))

    # C02: Mode 1b — Dim 18 58-line Frobenius Eq. (1), Lemma 2.5 norm-1 exclusion, Prop. 2.8 A_1^{18} exclusion
    written.append(_write(
        "C02_dim18_58_frobenius_roots.json", "C02", "dim18_57_lines_construction",
        {"submode": "dim18_58_frobenius_and_roots", "hypothetical_lines": 58, "ambient_dim": 18},
    ))

    # C03: Mode 2a — Binary Golay code G_{23} full 4096-word enumerator, Steiner S(4,7,23) lambdas, 5 weight-100 lifts
    written.append(_write(
        "C03_golay23_and_weight100_lifts.json", "C03", "leech_golay_sections_and_ghw",
        {"submode": "golay23_weight_enumerator_and_table13"},
    ))

    # C04..C06: Mode 2b — Exact nested Leech sections dim 22 (176 axes), dim 21 (126 axes), dim 20 (90 axes)
    written.append(_write(
        "C04_leech_section_dim22_176.json", "C04", "leech_golay_sections_and_ghw",
        {"submode": "nested_leech_sections_276_176_126_90", "target_dim": 22},
    ))
    written.append(_write(
        "C05_leech_section_dim21_126.json", "C05", "leech_golay_sections_and_ghw",
        {"submode": "nested_leech_sections_276_176_126_90", "target_dim": 21},
    ))
    written.append(_write(
        "C06_leech_section_dim20_90.json", "C06", "leech_golay_sections_and_ghw",
        {"submode": "nested_leech_sections_276_176_126_90", "target_dim": 20},
    ))

    # C07..C10: Mode 3a — Exact Theorem 5.1 fixed-angle intervals (zero-float integer squaring)
    for cid, fname, q, k, t, r, dm, dp in [
        ("C07", "C07_thm51_interval_q19_k7.json", 19, 7, 2, 0, 49, 51),
        ("C08", "C08_thm51_interval_q111_k23.json", 111, 23, 2, 0, 529, 539),
        ("C09", "C09_thm51_interval_q321_k7.json", 321, 7, 34, 9, 945, 952),
        ("C10", "C10_thm51_interval_q5601_k23.json", 5601, 23, 102, 55, 28129, 28155),
    ]:
        written.append(_write(
            fname, cid, "fixed_angle_intervals_and_circulants",
            {
                "submode": "thm51_interval_arithmetic",
                "odd_q": q, "excess_k": k,
                "expected_t": t, "expected_r": r,
                "expected_d_minus": dm, "expected_d_plus": dp,
            },
        ))

    # C11..C12: Mode 3b — Explicit q=19 Seidel-block Gram matrices (u=0: 56 lines in R^49; u=2: 58 lines in R^51)
    written.append(_write(
        "C11_thm51_q19_56_lines_dim49.json", "C11", "fixed_angle_intervals_and_circulants",
        {"submode": "thm51_explicit_gram_q19", "extension_u": 0},
    ))
    written.append(_write(
        "C12_thm51_q19_58_lines_dim51.json", "C12", "fixed_angle_intervals_and_circulants",
        {"submode": "thm51_explicit_gram_q19", "extension_u": 2},
    ))

    # C13..C14: Mode 4a — Theorem 5.2 Paley symmetric conference matrices (p=5 -> (9,12), p=13 -> (21,28))
    written.append(_write(
        "C13_thm52_paley_p5_dim9_12.json", "C13", "conference_irrational_and_one_seventh",
        {"submode": "thm52_paley_conference", "prime_p": 5, "t_copies": 2},
    ))
    written.append(_write(
        "C14_thm52_paley_p13_dim21_28.json", "C14", "conference_irrational_and_one_seventh",
        {"submode": "thm52_paley_conference", "prime_p": 13, "t_copies": 2},
    ))

    # C15..C16: Mode 4b — Proposition 5.3 exact cosine-1/7 Gram matrices: N_{1/7}(10)=12, N_{1/7}(11)=13
    written.append(_write(
        "C15_prop53_q7_dim10_12.json", "C15", "conference_irrational_and_one_seventh",
        {"submode": "prop53_cosine_one_seventh_gram", "num_lines": 12, "expected_dim": 10},
    ))
    written.append(_write(
        "C16_prop53_q7_dim11_13.json", "C16", "conference_irrational_and_one_seventh",
        {"submode": "prop53_cosine_one_seventh_gram", "num_lines": 13, "expected_dim": 11},
    ))

    for p in written:
        res = verify_file(p)
        print(f"[GEN+PASS] {res['cert_id']} -> {p.name}")
    print(f"Generated and verified {len(written)} certificates.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
