# EQUIANGULAR-18-20-CERT-1.0

Independent zero-floating-point exact rational $LDL^T$ and constructive Lean 4.35.0 companion verification suite for Valjakas Djaljapayan, Zhen-Qi Liao, and Wei-Hsuan Yu's *"Real equiangular lines in dimensions 18–20 and sharp fixed-angle bounds"* (`arXiv:2611.34855v1`, November 25, 2026), determining $N(18)=57$, $N(19)=72$, $N(20)=90$ and sharp fixed-angle intervals.

## Reproduction
```bash
(cd lean && lake build)
python -m src.equiangular_18_20_verifier certificates
pytest -q
```

## Licenses
- Code, Lean 4 proofs, scripts, and certificates: **MIT** (`LICENSE-CODE`)
- Manuscript and figures: **CC-BY-4.0** (`LICENSE-DOCS`)
