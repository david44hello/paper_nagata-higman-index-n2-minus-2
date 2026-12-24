# Improving Razmyslov's (1974) bound: the Nagata–Higman index is at most n² − 2 for n ≥ 3

**Author:** Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/MLKYE.OWWFR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25593787  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23627984  
**Hexagon Math:** https://hexagonmath.org/2611.00526  
**arXiv:** https://arxiv.org/abs/2611.26641  
**Expanded version (with further results):** https://doi.org/10.5281/zenodo.23624549  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_nagata-higman-index-n2-minus-2/tree/main/timestamps

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/papers_supporting_materials/tree/nagata-higman-index-v1.12/nagata-higman-index/lean (checked with lake comparator using nanoda 0.4.32). 74 of 147 checked statements are proved unconditionally using only Lean's three standard axioms, and 73 rest on cited results (not formalized in Lean): 57 are proved from cited hypotheses (a Young system for 56, Frobenius' A_N-splitting for 4 of those, and Kuzmin's non-membership fact for 1, passed as explicit hypotheses), and 16 (including Theorems A and B, Lemma 4.3, d(6) <= 34, Corollary 1.1, and index and example parts of Proposition 2.1 and Remarks 2.3 and 4.4) use 3 explicitly declared cited axioms (Young's irreducible representations of S_N, Frobenius' theorem on A_N, and the Procesi–Formanek theorem on matrix invariants).

## Contents

- `paper/Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf` — preprint PDF (v2, 14 pages).
- `paper/Goel_Razmyslov_bound_Nagata_Higman_index_v2.tex` — complete LaTeX source.
- `SHA256SUMS` — SHA-256 checksums of the files in this repository.

The Lean 4 formalization is preserved at the fixed tag in the shared repository: https://github.com/david44hello/papers_supporting_materials/tree/nagata-higman-index-v1.12/nagata-higman-index

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
