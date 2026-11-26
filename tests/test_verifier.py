"""Unit, forgery, AST zero-float, and exact-Gram tests for EQUIANGULAR-18-20-CERT-1.0."""

from __future__ import annotations

import ast
import copy
import json
import pathlib
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src import equiangular_18_20_verifier as V

CERTS_DIR = ROOT / "certificates"


def _load(name: str) -> dict:
    return json.loads((CERTS_DIR / name).read_text(encoding="utf-8"))


def test_ast_zero_float_and_no_forbidden_imports() -> None:
    src_path = ROOT / "src" / "equiangular_18_20_verifier.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            pytest.fail(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.Div):
            pytest.fail(f"Forbidden true-division operator / at line {node.lineno}")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            pytest.fail(f"Forbidden true-division /= at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in {"math", "numpy", "scipy", "decimal"}
        if isinstance(node, ast.ImportFrom):
            assert node.module not in {"math", "numpy", "scipy", "decimal"}


@pytest.mark.parametrize("cert_path", sorted(CERTS_DIR.glob("*.json")), ids=lambda p: p.name)
def test_all_16_canonical_certificates_pass(cert_path: pathlib.Path) -> None:
    res = V.verify_file(cert_path)
    assert res["schema_version"] == V.SCHEMA_VERSION
    assert res["cert_id"].startswith("C")


def test_dim18_57_lines_and_leech_90_lines_exact() -> None:
    r01 = V.verify_file(CERTS_DIR / "C01_dim18_57_lines_gram.json")
    assert r01["num_lines"] == 57 and r01["rank"] == 18 and r01["nullity"] == 39
    r06 = V.verify_file(CERTS_DIR / "C06_leech_section_dim20_90.json")
    assert r06["num_axes"] == 90 and r06["rank"] == 20 and r06["nullity"] == 70


def test_thm51_additional_examples_q5601_k7_and_q6001_k23() -> None:
    # Also test the remaining 2 rows of Section 5.1's table: (5601, k=7) and (6001, k=23)
    c1 = {
        "schema_version": V.SCHEMA_VERSION, "cert_id": "EXTRA-1",
        "mode": "fixed_angle_intervals_and_circulants",
        "payload": {"submode": "thm51_interval_arithmetic", "odd_q": 5601, "excess_k": 7,
                    "expected_t": 562, "expected_r": 9, "expected_d_minus": 15729, "expected_d_plus": 16703},
    }
    c2 = {
        "schema_version": V.SCHEMA_VERSION, "cert_id": "EXTRA-2",
        "mode": "fixed_angle_intervals_and_circulants",
        "payload": {"submode": "thm51_interval_arithmetic", "odd_q": 6001, "excess_k": 23,
                    "expected_t": 108, "expected_r": 23, "expected_d_minus": 29785, "expected_d_plus": 30167},
    }
    c3 = {
        "schema_version": V.SCHEMA_VERSION, "cert_id": "EXTRA-3",
        "mode": "fixed_angle_intervals_and_circulants",
        "payload": {"submode": "thm51_explicit_gram_q19", "extension_u": 1},
    }
    c4 = {
        "schema_version": V.SCHEMA_VERSION, "cert_id": "EXTRA-4",
        "mode": "conference_irrational_and_one_seventh",
        "payload": {"submode": "thm52_paley_conference", "prime_p": 17, "t_copies": 2},
    }
    assert V.verify_certificate(c1)["interval_length"] == 975
    assert V.verify_certificate(c2)["interval_length"] == 383
    r3 = V.verify_certificate(c3)
    assert r3["num_lines"] == 57 and r3["rank"] == 50
    r4 = V.verify_certificate(c4)
    assert r4["dim"] == 27 and r4["num_lines"] == 36


# Adversarial forgery rejections
def test_reject_float_and_dup_json(tmp_path: pathlib.Path) -> None:
    p1 = tmp_path / "f.json"
    p1.write_text('{"x": 0.2}', encoding="utf-8")
    with pytest.raises(V.VerificationError, match="floating-point"):
        V.verify_file(p1)
    p2 = tmp_path / "d.json"
    p2.write_text('{"a": 1, "a": 2}', encoding="utf-8")
    with pytest.raises(V.VerificationError, match="Duplicate"):
        V.verify_file(p2)


def test_reject_wrong_dim18_rank() -> None:
    c = _load("C01_dim18_57_lines_gram.json")
    c["payload"]["expected_dim"] = 17
    with pytest.raises(V.VerificationError, match="rank=18"):
        V.verify_certificate(c)


def test_reject_even_q_in_thm51() -> None:
    c = _load("C07_thm51_interval_q19_k7.json")
    c["payload"]["odd_q"] = 20
    with pytest.raises(V.VerificationError, match="odd"):
        V.verify_certificate(c)


def test_reject_empty_interval_q17_k7() -> None:
    c = {
        "schema_version": V.SCHEMA_VERSION, "cert_id": "BAD-INT",
        "mode": "fixed_angle_intervals_and_circulants",
        "payload": {"submode": "thm51_interval_arithmetic", "odd_q": 17, "excess_k": 7},
    }
    with pytest.raises(V.VerificationError, match="Empty interval"):
        V.verify_certificate(c)


def test_reject_paley_p_not_1_mod_4() -> None:
    c = _load("C13_thm52_paley_p5_dim9_12.json")
    c["payload"]["prime_p"] = 7
    with pytest.raises(V.VerificationError, match="1 mod 4"):
        V.verify_certificate(c)


def test_reject_prop53_mismatch() -> None:
    c = _load("C15_prop53_q7_dim10_12.json")
    c["payload"]["num_lines"] = 13
    with pytest.raises(V.VerificationError, match="Relative bound mismatch"):
        V.verify_certificate(c)


def test_reject_invalid_schema_and_mode() -> None:
    bad = copy.deepcopy(_load("C01_dim18_57_lines_gram.json"))
    bad["schema_version"] = "BAD"
    with pytest.raises(V.VerificationError, match="schema_version"):
        V.verify_certificate(bad)
    bad["schema_version"] = V.SCHEMA_VERSION
    bad["mode"] = "unknown"
    with pytest.raises(V.VerificationError, match="Unknown verification mode"):
        V.verify_certificate(bad)


def test_reject_dir_and_oversized(tmp_path: pathlib.Path) -> None:
    with pytest.raises(V.VerificationError, match="regular file"):
        V.verify_file(tmp_path)
    big = tmp_path / "big.json"
    big.write_bytes(b" " * (V.MAX_JSON_BYTES + 1))
    with pytest.raises(V.VerificationError, match="size"):
        V.verify_file(big)
