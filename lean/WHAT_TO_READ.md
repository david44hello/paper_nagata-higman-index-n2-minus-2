# Verification Guide (`NagataHigman`)

This guide explains the structure, hypotheses, proof routes, and verification checks of the minimal Lean 4 formalization of *Improving Razmyslov's (1974) bound: the Nagata–Higman index is at most $n^2 - 2$ for $n \ge 3$* (version 2).

The comments above the compared theorems name all cited external hypotheses and principal mathematical conditions. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. File layout (minimal proof tree)

All 37 Lean modules under `NagataHigman/` are reachable from `RegistrySolution`. The remaining 4 Lean files provide the library umbrella entry point (`NagataHigman.lean`), comparison challenge (`RegistryChallenge.lean`), comparison solution (`RegistrySolution.lean`), and axiom-reporting driver (`PrintAxioms.lean`):

- `RegistryChallenge.lean`: standalone pure-Mathlib statement file (`module`, focused Mathlib imports only, zero imports from `NagataHigman.*`) defining the shared objects (`FreeNUAlg`, `TIdeal`, `nhIndex`, `GrpAlg`, `cycleSpan`, `Shape`, `SYT`, `YoungSystem`, `AlternatingSplit`, `MatPoly`, `matInvariants`, `tracePolys`, `ProcesiFormanekHyp`) and stating the 20 compared theorems with open proof placeholders.
- `RegistrySolution.lean`: entry point for `lake comparator`, re-exporting `NagataHigman.Paper.Statements`.
- `NagataHigman.lean`: umbrella library entry point (same public re-export as `RegistrySolution.lean`).
- `NagataHigman/Defs/All.lean`: single shared definitions module containing the exact same definitions and Mathlib imports as `RegistryChallenge.lean`.
- `NagataHigman/Defs/{Spanning,WordCycle,TwoCornerSteps}.lean`: internal proof-only definitions (multilinear spanning elements `L`, word-to-cycle bijection `Φ`, and Lemma 4.2 operators `Q_±`, `D`).
- `NagataHigman/Proofs/`: complete proofs organized by mathematical layer:
  - Free-algebra & Formanek criterion (`FreeAlgebraLayer`, `Arcs`, `WordSide`, `AltIdeal`, `PropExact`, `Criterion`, `BaseChange`).
  - Symmetric-group blocks, Jucys–Murphy elements, and Young tableaux (`Blocks`, `BlocksOrth`, `BlockIdeal`, `JucysMurphy`, `Tableaux`, `SytConnect`, `ContentGap`, `Restriction`, `SignTwist`, `Shapes`).
  - One-corner step and Theorem A (`Lemma31`, `MainTheorems`, `Section4Remarks`).
  - Two-corner step and Theorem B (`TwoCorner/{Spectral,Gamma,GammaC,Lemma41,Lemma42Steps,Lemma42Chain,Lemma42,Section4,Theorem44}`).
  - Matrix invariants and Corollary 1.1 (`MatInvDensity`, `MatInvDescent`, `MatrixInvariants`).
- `NagataHigman/Paper/Statements.lean`: proves all 20 compared declarations matching `RegistryChallenge.lean` verbatim.
- `PrintAxioms.lean`: prints `#check` and `#print axioms` for all 20 compared theorems.
- `comparator.json`: configuration for `lake comparator` (all 20 theorems, permitting only `propext`, `Classical.choice`, `Quot.sound`, with `enable_nanoda: true`).
- `FROZEN_STATEMENTS_SHA256SUMS`: SHA-256 manifest of the statement and comparator configuration files (paths relative to the repository root).

## 2. Explicit typed hypotheses (zero custom Lean axioms)

All three packages of cited results from the published literature are explicitly formulated in Lean and passed as typed parameters to the theorems that use them, with zero `axiom` declarations anywhere in the repository:

1. **`YoungSystem F N`** (used by 10 theorems over arbitrary characteristic-0 fields `F`, and over `ℂ` by 6 further theorems): packages the classical Wedderburn decomposition and Fourier inversion for `F[S_N]` (`[Ja78, Thm. 4.12]`, `[CST10, Ch. 1]`), the existence of a Young (Gelfand–Tsetlin) basis `{v_T}` indexed by standard Young tableaux with Jucys–Murphy eigenvalues `c_T(k)` (`[Ju74]`, `[Mu81]`, `[OV96]`), and the sign-twist isomorphism `S^{λ'} ≅ S^λ ⊗ sgn` (`[Ja78, Thm. 6.7]`).
2. **`AlternatingSplit Y`** (used by `lem_4_3`, `thm_B`, `thm_B_algebra`, `intro_d6`, `cor_1_1`, `cor_1_1_functions`): packages Frobenius' theorem on the restriction of a self-conjugate complex Specht module `S^λ` (`N ≥ 2`) to `A_N` (`[JK81, §2.5, Thm. 2.5.13]`): `Res_{A_N} S^λ = V_+ ⊕ V_-` into two non-isomorphic irreducible `A_N`-modules with `χ_+(σ) = χ_-(σ)` for every even `σ` whose cycle type differs from the diagonal hook lengths `h(λ)`.
3. **`ProcesiFormanekHyp K n k m`** (used only by `cor_1_1` and `cor_1_1_functions`, applied at `K = AlgebraicClosure F` and `m = n^2 - 2`): packages the Procesi–Formanek generation inclusion over an algebraically closed field of characteristic 0 (`[Pr76, Thm. 3.3]`, `[Fo86, Thm. 6]`, `[Dr95, Thms. 5.3 and 5.6]`). Neither Theorem A nor Theorem B uses this hypothesis; the reverse inclusion and descent to `F` are proved in Lean.

No new mathematical result of this paper is assumed, and no external computational result or unchecked numerical calculation is assumed (`native_decide` is unused).

## 3. Alternate proof routes and modelling notes

- **Indexing:** Lean uses 0-based letters `x_0, x_1, …` (`letter F i`), 0-based permutation points `Fin N = {0, …, N-1}`, and 0-based tableau cells `(row, col)` (matching Mathlib's `YoungDiagram`), corresponding to the paper's 1-based `{1, …, N}`.
- **Guarding `sInf ∅ = 0` in `nhIndex`:** `nhIndex F n` is defined as `sInf {m | 1 ≤ m ∧ firstLettersProd F m ∈ TIdeal F n}`. Every direct upper-bound theorem (`rem_2_3_razmyslov`, `thm_A`, `thm_B`, `intro_d6`) proves the direct T-ideal membership `firstLettersProd F m ∈ TIdeal F n` alongside `nhIndex F n ≤ m`, and `prop_2_1_index` takes `Y0 : YoungSystem F (n^2 + 1)` to ensure the set is nonempty.
- **Strengthenings and generalizations:** `prop_2_1`, `prop_2_1_iff`, and `prop_2_1_index` hold for all `n, m ≥ 1` (strengthening the paper's `m ≥ n`); `lem_4_1` and `lem_4_2` hold over any field `F` of characteristic 0 admitting a Young system (generalizing the paper's `ℂ`); and `lem_4_3_selfconj` holds for `n ≥ 2`. The forward direction of Remark 2.2 is proved internally as `rem_2_2_forward_general` in `Proofs/Criterion.lean`.
- **Branching `(F5)` and Burnside `(F6)`:** neither is assumed as an extra hypothesis; what the proofs need is derived directly from `YoungSystem` (Okounkov–Vershik eigenvalue argument in `Proofs/Restriction.lean`).
- **Base change for Theorem B:** `thm_B` proves `firstLettersProd ℂ (n^2 - 2) ∈ TIdeal ℂ n` from `lem_4_3` and transfers T-ideal membership `ℂ → ℚ → F` directly in `Proofs/BaseChange.lean` for any field `F` of characteristic 0.
- **Descent for Corollary 1.1:** Lean proves Corollary 1.1 using base change to `AlgebraicClosure F`, preservation of conjugation invariance under scalar extension (`Proofs/MatInvDensity.lean`), and linear-algebraic descent for trace polynomials defined over `F` (`Proofs/MatInvDescent.lean`). It does not reproduce the homogeneous-coordinate and dimension-counting argument of the paper's proof (lines 166–176).

## 4. Independent checks

- **Lean 4 kernel (`lake --no-cache build` and `lake env lean PrintAxioms.lean`):** typechecks the 39 default-build Lean modules (all 37 modules under `NagataHigman/`, `NagataHigman.lean`, and `RegistrySolution.lean`) and runs `PrintAxioms.lean` to print the transitive axiom dependencies of all 20 compared theorems (`propext`, `Classical.choice`, `Quot.sound` only).
- **Standalone `nanoda` kernel (via `lake comparator` with `enable_nanoda: true`):** exports all declarations needed by the 20 compared theorems and independently re-checks every proof term under a separate Rust kernel, rejecting any unpermitted axiom.
- **Comparator (`lake comparator --config=comparator.json`):** verifies that the 20 selected solution theorem statements in `RegistrySolution` match their counterparts in `RegistryChallenge`, and enforces the permitted axiom list (`propext`, `Classical.choice`, `Quot.sound`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
