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

Lean 4 source: https://github.com/david44hello/paper_nagata-higman-index-n2-minus-2/tree/main/lean (20 statements compared in `RegistryChallenge.lean` with `lake comparator` using `nanoda` 0.4.32). Of these 20 statements — covering Theorems A and B, Corollary 1.1, Proposition 2.1, Lemmas 3.1, 4.1, 4.2, and 4.3, Remarks 2.3 and 4.4, and `d(6) <= 34` (with the forward direction of Remark 2.2 proved internally and used in Theorems A and B) — 4 are proved without cited external inputs from Lean's three standard axioms, and 16 are proved from three named published theorems passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms): Young's irreducible representations of `S_N` (`YoungSystem`), Frobenius' theorem on `A_N`-splitting (`AlternatingSplit`), and the Procesi–Formanek theorem on matrix invariants (`ProcesiFormanekHyp`), with no new mathematical result of this paper assumed. The Lean footnote in the frozen version 2 paper describes an earlier, larger formalization with 147 checked statements; this repository contains a separate minimal 20-statement package in which the cited results are explicit theorem inputs.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000067&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nagata-higman-index-n2-minus-2/

## Contents

- `paper/Goel_Razmyslov_bound_Nagata_Higman_index_v2.pdf` — preprint PDF (v2, 14 pages).
- `paper/Goel_Razmyslov_bound_Nagata_Higman_index_v2.tex` — complete LaTeX source.
- `lean/` — the Lean 4 formalization (minimal 20-statement package).
- `SHA256SUMS` — SHA-256 checksums of the files in this repository.

The earlier 147-statement formalization referenced in the frozen version 2 paper remains preserved at the fixed tag in the shared repository: https://github.com/david44hello/papers_supporting_materials/tree/nagata-higman-index-v1.12/nagata-higman-index

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 files and repository documentation (`lean/`):** Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 08:46:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981420** (`2026-12-24 09:45:19 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
