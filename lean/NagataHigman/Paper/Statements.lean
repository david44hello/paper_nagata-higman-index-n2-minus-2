/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import NagataHigman.Defs.All
import NagataHigman.Proofs.MainTheorems
import NagataHigman.Proofs.MatrixInvariants
import NagataHigman.Proofs.PropExact
import NagataHigman.Proofs.Section4Remarks
import NagataHigman.Proofs.TwoCorner.Lemma41
import NagataHigman.Proofs.TwoCorner.Lemma42
import NagataHigman.Proofs.TwoCorner.Theorem44

/-!
# Proved Headline Statements (`NagataHigman`)

All 20 compared theorems of the paper (4 unconditional + 16 conditional on explicit typed hypotheses,
zero custom Lean axioms), matching `RegistryChallenge.lean` verbatim.
-/

@[expose] public section

noncomputable section

namespace NagataHigman

open Equiv Finset Matrix

universe u

theorem F0_Ro22 (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    firstLettersProd F m ∈ TIdeal F n ↔
      ∀ (R : Type u) [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R],
        (∀ x : R, nuPow x n = 0) → ∀ xs : Fin m → R, tupleProd m xs = 0 := by
  have _ := hn
  exact NagataHigman.Proofs.mem_TIdeal_iff_forall_nil (F := F) (n := n) m hm

theorem cor_1_1_polyfun (F : Type u) [Field F] [CharZero F] (n k : ℕ) :
    Function.Injective fun (p : MatPoly F n k) (X : Fin k → Matrix (Fin n) (Fin n) F) =>
      MvPolynomial.eval (tupleCoords X) p :=
  NagataHigman.Proofs.matPoly_eval_injective

theorem lem_3_1_square (n : ℕ) (lam : Shape (n ^ 2)) (h : lam.InBox n) :
    lam.parts = Multiset.replicate n n :=
  NagataHigman.Proofs.lem_3_1_square_proved n lam h

theorem lem_4_3_selfconj (n : ℕ) (hn : 2 ≤ n) (lam : Shape (n ^ 2 - 1)) (h : lam.InBox n) :
    lam.conjugate = lam :=
  NagataHigman.Proofs.thm_4_4_selfconj_proved n hn lam h

theorem prop_2_1 (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Y : YoungSystem F (m + 1)) :
    Module.finrank F (multilinIdentities F n m) +
      Module.finrank F (cycleSpan F (m + 1) ⊓ Y.boxSum n : Submodule F (GrpAlg F (m + 1))) =
      m.factorial :=
  NagataHigman.Proofs.prop_2_1_general n m hn hm Y

theorem prop_2_1_iff (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Y : YoungSystem F (m + 1)) :
    firstLettersProd F m ∈ TIdeal F n ↔ cycleSpan F (m + 1) ⊓ Y.boxSum n = ⊥ :=
  NagataHigman.Proofs.prop_2_1_iff_general n m hn hm Y

theorem prop_2_1_index (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Y : YoungSystem F (m + 1)) (Y0 : YoungSystem F (n ^ 2 + 1)) :
    nhIndex F n ≤ m ↔ cycleSpan F (m + 1) ⊓ Y.boxSum n = ⊥ :=
  (NagataHigman.Proofs.nhIndex_le_iff_of_mem F (m₀ := n ^ 2) (Nat.one_le_pow _ _ (by omega))
    (NagataHigman.Proofs.razmyslov_mem n hn Y0) m hm).trans (prop_2_1_iff F n m hn hm Y)

theorem rem_2_3_razmyslov (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 1 ≤ n)
    (Y : YoungSystem F (n ^ 2 + 1)) :
    firstLettersProd F (n ^ 2) ∈ TIdeal F n ∧ nhIndex F n ≤ n ^ 2 := by
  have hmem := NagataHigman.Proofs.razmyslov_mem n hn Y
  exact ⟨hmem, NagataHigman.Proofs.nhIndex_le F (Nat.one_le_pow _ _ (by omega)) hmem⟩

theorem lem_3_1 (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2)) :
    cycleSpan F (n ^ 2) ⊓ Y.boxSum n = ⊥ :=
  NagataHigman.Proofs.lem_3_1_general n hn rfl Y

theorem thm_A (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2)) :
    firstLettersProd F (n ^ 2 - 1) ∈ TIdeal F n ∧ nhIndex F n ≤ n ^ 2 - 1 := by
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  have heq : n ^ 2 - 1 + 1 = n ^ 2 := by omega
  have hmem := NagataHigman.Proofs.thm_A_mem n hn (heq ▸ Y)
  exact ⟨hmem, NagataHigman.Proofs.nhIndex_le F (by omega) hmem⟩

theorem thm_A_algebra (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2))
    (R : Type*) [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R]
    (hnil : ∀ x : R, nuPow x n = 0) (xs : Fin (n ^ 2 - 1) → R) :
    tupleProd (n ^ 2 - 1) xs = 0 := by
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  exact NagataHigman.Proofs.tupleProd_eq_zero_of_mem (F := F) (by omega) (thm_A F n hn Y).1 hnil xs

theorem lem_4_1 (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2 - 1))
    (lam : Shape (n ^ 2 - 1)) (hlam : lam.InBox n) (f : GrpAlg F (n ^ 2 - 1)) (hf : f ∈ Y.block lam) :
    (∀ σ : Perm (Fin (n ^ 2 - 1)), (∃ j, σ j = j) → f.coeff σ = 0) ↔
      ∀ j : Fin (n ^ 2 - 1),
        Y.rhoAlg lam f * Y.rhoAlg lam (starElem F j) =
          -(Y.rhoAlg lam (starElem F j) * Y.rhoAlg lam f) :=
  NagataHigman.Proofs.lem_4_1_nu n hn Y lam hlam hf

theorem lem_4_2 (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2 - 1))
    (lam : Shape (n ^ 2 - 1)) (hlam : lam.InBox n)
    (Z : Matrix (Fin (Y.dim lam)) (Fin (Y.dim lam)) F)
    (hZ : ∀ j : Fin (n ^ 2 - 1), Z * Y.rhoAlg lam (starElem F j) =
      Y.rhoAlg lam (starElem F j) * Z) :
    ∃ c : F, Z = c • 1 :=
  NagataHigman.Proofs.lem_4_2_general_chain n hn Y lam hlam Z hZ

theorem rem_4_4_index (F : Type u) [Field F] [CharZero F] (Y3 : YoungSystem F 3) (Y4 : YoungSystem F 4) :
    nhIndex F 2 = 3 := by
  have hA := thm_A F 2 le_rfl Y4
  have hup : nhIndex F 2 ≤ 3 := hA.2
  have hnot : ¬ nhIndex F 2 ≤ 2 := by
    intro hle
    have hmem2 : firstLettersProd F 2 ∈ TIdeal F 2 :=
      (NagataHigman.Proofs.nhIndex_le_iff_of_mem F (m₀ := 3) (by norm_num) hA.1 2 (by norm_num)).1 hle
    have hbot := (prop_2_1_iff F 2 2 (by norm_num) (by norm_num) Y3).1 hmem2
    obtain ⟨hf, hne0⟩ := NagataHigman.Proofs.rem_4_5_element_of Y3
    have hmem : perm F (finRotate 3) - perm F (finRotate 3)⁻¹ ∈ (⊥ : Submodule F (GrpAlg F 3)) := hbot ▸ hf
    exact hne0 ((Submodule.mem_bot F).1 hmem)
  omega

theorem lem_4_3 (n : ℕ) (hn : 3 ≤ n) (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y) :
    cycleSpan ℂ (n ^ 2 - 1) ⊓ Y.boxSum n = ⊥ :=
  NagataHigman.Proofs.thm_4_4_general n hn Y hsplit

theorem thm_B (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 3 ≤ n)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y) :
    firstLettersProd F (n ^ 2 - 2) ∈ TIdeal F n ∧ nhIndex F n ≤ n ^ 2 - 2 := by
  have h9 : 9 ≤ n ^ 2 := by nlinarith
  have hmem : firstLettersProd F (n ^ 2 - 2) ∈ TIdeal F n := by
    have haux : ∀ (N : ℕ) (hN : N = n ^ 2 - 2 + 1) (Y : YoungSystem ℂ N),
        AlternatingSplit Y → firstLettersProd F (n ^ 2 - 2) ∈ TIdeal F n := by
      rintro _ rfl Y hs
      exact NagataHigman.Proofs.thm_B_mem F n hn Y hs
    exact haux (n ^ 2 - 1) (by omega) Y hsplit
  exact ⟨hmem, NagataHigman.Proofs.nhIndex_le F (by omega) hmem⟩

theorem thm_B_algebra (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 3 ≤ n)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y)
    (R : Type*) [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R]
    (hnil : ∀ x : R, nuPow x n = 0) (xs : Fin (n ^ 2 - 2) → R) :
    tupleProd (n ^ 2 - 2) xs = 0 := by
  have h9 : 9 ≤ n ^ 2 := by nlinarith
  exact NagataHigman.Proofs.tupleProd_eq_zero_of_mem (F := F) (by omega) (thm_B F n hn Y hsplit).1 hnil xs

theorem intro_d6 (F : Type u) [Field F] [CharZero F] (Y : YoungSystem ℂ 35) (hsplit : AlternatingSplit Y) :
    firstLettersProd F 34 ∈ TIdeal F 6 ∧ nhIndex F 6 ≤ 34 :=
  thm_B F 6 (by norm_num) Y hsplit

theorem cor_1_1 (F : Type u) [Field F] [CharZero F] (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y)
    (hPF : ProcesiFormanekHyp (AlgebraicClosure F) n k (n ^ 2 - 2)) :
    matInvariants F n k = (Algebra.adjoin F (tracePolys F n k (n ^ 2 - 2)) : Set (MatPoly F n k)) := by
  have h9 : 9 ≤ n ^ 2 := by nlinarith
  exact NagataHigman.Proofs.matInvariants_eq_adjoin_of_ext (K := AlgebraicClosure F) (n ^ 2 - 2)
    (hPF (by omega) hk (by omega) (thm_B (AlgebraicClosure F) n hn Y hsplit).1)

theorem cor_1_1_functions (F : Type u) [Field F] [CharZero F] (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y)
    (hPF : ProcesiFormanekHyp (AlgebraicClosure F) n k (n ^ 2 - 2))
    (f : (Fin k → Matrix (Fin n) (Fin n) F) → F)
    (hpoly : ∃ p : MatPoly F n k, ∀ X, f X = MvPolynomial.eval (tupleCoords X) p)
    (hinv : ∀ (g : GL (Fin n) F) X, f (fun i => (g : Matrix (Fin n) (Fin n) F) * X i *
      ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) = f X) :
    f ∈ Algebra.adjoin F {t | ∃ w : List (Fin k), 1 ≤ w.length ∧ w.length ≤ n ^ 2 - 2 ∧
      t = fun X => Matrix.trace (w.map X).prod} := by
  obtain ⟨p, hp⟩ := hpoly
  let Φ : MatPoly F n k →ₐ[F] ((Fin k → Matrix (Fin n) (Fin n) F) → F) :=
    AlgHom.pi fun X => MvPolynomial.aeval (tupleCoords X)
  have hpinv : p ∈ matInvariants F n k := fun g X => by rw [← hp, ← hp]; exact hinv g X
  rw [cor_1_1 F n k hn hk Y hsplit hPF] at hpinv
  have hmem : Φ p ∈ (Algebra.adjoin F (tracePolys F n k (n ^ 2 - 2))).map Φ := ⟨p, hpinv, rfl⟩
  rw [AlgHom.map_adjoin] at hmem
  have hf : f = Φ p := funext fun X => by simp [Φ, hp, MvPolynomial.aeval_eq_eval]
  rw [hf]
  refine Algebra.adjoin_mono ?_ hmem
  rintro _ ⟨q, ⟨w, h1, h2, rfl⟩, rfl⟩
  refine ⟨w, h1, h2, funext fun X => ?_⟩
  simp [Φ, MvPolynomial.aeval_eq_eval, NagataHigman.Proofs.eval_tracePoly]

end NagataHigman

end
