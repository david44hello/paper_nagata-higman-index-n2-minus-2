/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Lattice.Nat

@[expose] public section

noncomputable section

namespace NagataHigman

open Equiv Finset Matrix

universe u

/-! ### Free non-unital associative algebra, T-ideal, and Nagata–Higman index -/

/-- A tuple product `x 0 * x 1 * ⋯ * x (m-1)` in a type with multiplication and zero.
The empty product (`m = 0`) is defined to be `0`; the compared nil-product identities use positive lengths (`1 ≤ m`). -/
def tupleProd {R : Type*} [Mul R] [Zero R] : (m : ℕ) → (Fin m → R) → R
  | 0, _ => 0
  | 1, x => x 0
  | (m + 2), x => tupleProd (m + 1) (fun i => x i.castSucc) * x (Fin.last (m + 1))

/-- `x ^ n` in a non-unital algebra: the product of `n` copies of `x` (meaningful for `1 ≤ n`). -/
def nuPow {R : Type*} [Mul R] [Zero R] (x : R) (n : ℕ) : R :=
  tupleProd n (fun _ => x)

/-- The free non-unital associative algebra `F⟨X⟩` on countably many letters `x_0, x_1, …`. -/
abbrev FreeNUAlg (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (FreeSemigroup ℕ)

/-- The letter `x_i` in `F⟨X⟩` (0-indexed; the paper writes `x_{i+1}`). -/
def letter (F : Type*) [Field F] (i : ℕ) : FreeNUAlg F :=
  MonoidAlgebra.single (FreeSemigroup.of i) (1 : F)

/-- A subspace `S ⊆ F⟨X⟩` is a T-ideal: a two-sided ideal closed under every non-unital `F`-algebra endomorphism. -/
structure IsTIdeal (F : Type*) [Field F] (S : Submodule F (FreeNUAlg F)) : Prop where
  mul_left : ∀ r a : FreeNUAlg F, a ∈ S → r * a ∈ S
  mul_right : ∀ r a : FreeNUAlg F, a ∈ S → a * r ∈ S
  endo : ∀ (φ : FreeNUAlg F →ₙₐ[F] FreeNUAlg F) (a : FreeNUAlg F), a ∈ S → φ a ∈ S

/-- `T = (x^n)^T`: the smallest T-ideal of `F⟨X⟩` containing `x_0^n`. -/
def TIdeal (F : Type*) [Field F] (n : ℕ) : Submodule F (FreeNUAlg F) :=
  sInf {S | IsTIdeal F S ∧ nuPow (letter F 0) n ∈ S}

/-- The multilinear product `x_0 x_1 ⋯ x_{m-1}` (paper: `x_1 ⋯ x_m`). -/
def firstLettersProd (F : Type*) [Field F] (m : ℕ) : FreeNUAlg F :=
  tupleProd m (fun i => letter F i)

/-- The Nagata–Higman index `d(n) = min {m ≥ 1 : x_1 ⋯ x_m ∈ T}`. Every direct upper-bound theorem below also states
`firstLettersProd F m ∈ TIdeal F n` directly, guarding against `sInf ∅ = 0`. -/
def nhIndex (F : Type*) [Field F] (n : ℕ) : ℕ :=
  sInf {m | 1 ≤ m ∧ firstLettersProd F m ∈ TIdeal F n}

/-- The multilinear word `x_{w 0} x_{w 1} ⋯ x_{w (m-1)}` of a permutation `w` of `Fin m`. -/
def multilinWord (F : Type*) [Field F] {m : ℕ} (w : Perm (Fin m)) : FreeNUAlg F :=
  tupleProd m (fun i => letter F (w i))

/-- `V_m`: the multilinear polynomials in `x_0, …, x_{m-1}`, spanned by the `m!` multilinear words. -/
def multilinSpace (F : Type*) [Field F] (m : ℕ) : Submodule F (FreeNUAlg F) :=
  Submodule.span F (Set.range (multilinWord F (m := m)))

/-- `W_{n,m} = V_m ∩ T`. -/
def multilinIdentities (F : Type*) [Field F] (n m : ℕ) : Submodule F (FreeNUAlg F) :=
  multilinSpace F m ⊓ TIdeal F n

/-! ### Group algebra `F[S_N]` and named elements -/

/-- The group algebra `F[S_N]`. -/
abbrev GrpAlg (F : Type*) [Field F] (N : ℕ) : Type _ :=
  MonoidAlgebra F (Perm (Fin N))

/-- The basis element `σ ∈ F[S_N]`. -/
def perm (F : Type*) [Field F] {N : ℕ} (σ : Perm (Fin N)) : GrpAlg F N :=
  MonoidAlgebra.single σ (1 : F)

/-- The coefficient pairing `⟨a, b⟩ = ∑_σ a(σ) b(σ)`. -/
def coeffPairing (F : Type*) [Field F] {N : ℕ} (a b : GrpAlg F N) : F :=
  ∑ σ : Perm (Fin N), a.coeff σ * b.coeff σ

/-- `σ` is an `N`-cycle: a single cycle moving every point of `Fin N`. -/
def IsFullCycle {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  σ.IsCycle ∧ σ.support = Finset.univ

/-- `C_N`: the span of the `N`-cycles in `F[S_N]`. -/
def cycleSpan (F : Type*) [Field F] (N : ℕ) : Submodule F (GrpAlg F N) :=
  Submodule.span F (perm F '' {σ | IsFullCycle σ})

/-- `E_X = ∑_{π ∈ Sym(X)} sgn(π) π` for `X ⊆ Fin N`. -/
def altSum (F : Type*) [Field F] {N : ℕ} (X : Finset (Fin N)) : GrpAlg F N :=
  ∑ π ∈ univ.filter (fun π : Perm (Fin N) => π.support ⊆ X), ((Perm.sign π : ℤ) : F) • perm F π

/-- `E = ∑_{π ∈ S_{n+1}} sgn(π) π`, where `S_{n+1} ⊆ S_N` permutes `{0, …, n}` (used with `n + 1 ≤ N`). -/
def altGen (F : Type*) [Field F] (N n : ℕ) : GrpAlg F N :=
  altSum F (univ.filter (fun i : Fin N => (i : ℕ) ≤ n))

/-- The two-sided ideal of `F[S_N]` generated by `E`. -/
def altIdeal (F : Type*) [Field F] (N n : ℕ) : Submodule F (GrpAlg F N) :=
  Submodule.span F {x | ∃ g h : GrpAlg F N, x = g * altGen F N n * h}

/-- The Jucys–Murphy element `J_k = ∑_{i < k} (i k)`. -/
def jucysMurphy (F : Type*) [Field F] {N : ℕ} (k : Fin N) : GrpAlg F N :=
  ∑ i ∈ univ.filter (fun i : Fin N => i < k), perm F (swap i k)

/-- The star element `X^{(j)} = ∑_{i ≠ j} (i j)`. -/
def starElem (F : Type*) [Field F] {N : ℕ} (j : Fin N) : GrpAlg F N :=
  ∑ i ∈ univ.filter (fun i : Fin N => i ≠ j), perm F (swap i j)

/-- The sign twist `ε(a) = ∑_σ sgn(σ) a(σ) σ`. -/
def signTwist (F : Type*) [Field F] {N : ℕ} (a : GrpAlg F N) : GrpAlg F N :=
  ∑ σ : Perm (Fin N), (((Perm.sign σ : ℤ) : F) * a.coeff σ) • perm F σ

/-- The point stabilizer `Stab(j) = {σ : σ j = j}`. -/
def stab {N : ℕ} (j : Fin N) : Set (Perm (Fin N)) :=
  {σ | σ j = j}

/-! ### Partitions, Young diagrams, standard tableaux, and diagonal hooks -/

/-- A shape `λ ⊢ N`: a partition of `N`. -/
abbrev Shape (N : ℕ) : Type :=
  Nat.Partition N

namespace Shape

variable {N : ℕ}

/-- The Young diagram of `λ`. -/
def diagram (lam : Shape N) : YoungDiagram :=
  YoungDiagram.ofPartition lam

/-- `ℓ(λ)`: the number of rows. -/
def numRows (lam : Shape N) : ℕ :=
  Multiset.card lam.parts

/-- `λ_1`: the length of the first row (largest part). -/
def firstRow (lam : Shape N) : ℕ :=
  lam.parts.sup

/-- `λ ⊆ (n^n)`: the diagram fits in the `n × n` box. -/
def InBox (n : ℕ) (lam : Shape N) : Prop :=
  lam.numRows ≤ n ∧ lam.firstRow ≤ n

open scoped Classical in
/-- `h(λ)`: the multiset of diagonal hook lengths `h_{ii} = rowLen i + colLen i - 2 i - 1`. -/
def diagonalHooks (lam : Shape N) : Multiset ℕ :=
  ((range N).filter (fun i => (i, i) ∈ lam.diagram.cells)).val.map
    (fun i => lam.diagram.rowLen i + lam.diagram.colLen i - 2 * i - 1)

end Shape

/-- A standard Young tableau of shape `λ ⊢ N`, filled with `0, …, N-1`. -/
structure SYT {N : ℕ} (lam : Shape N) where
  pos : Fin N → ℕ × ℕ
  pos_injective : Function.Injective pos
  pos_mem : ∀ k, pos k ∈ lam.diagram.cells
  pos_mono : ∀ k l, (pos k).1 ≤ (pos l).1 → (pos k).2 ≤ (pos l).2 → k ≤ l

/-- The content `c_T(k)` = column minus row of the cell holding `k`. -/
def SYT.content {N : ℕ} {lam : Shape N} (T : SYT lam) (k : Fin N) : ℤ :=
  ((T.pos k).2 : ℤ) - ((T.pos k).1 : ℤ)

/-! ### Cited hypothesis 1: classical `S_N` representation theory (`YoungSystem`) -/

/-- A Young system for `S_N` over a field `F` (used in characteristic 0): matrix representations `ρ_λ`
satisfying the classical Wedderburn decomposition and Fourier inversion [Ja78 Thm. 4.12; CST10 Ch. 1],
Young (Gelfand–Tsetlin) basis with Jucys–Murphy eigenvalues [Ju74; Mu81; OV96], and sign twist
`S^{λ'} ≅ S^λ ⊗ sgn` [Ja78 Thm. 6.7]. Passed as an explicit typed hypothesis rather than a custom axiom. -/
structure YoungSystem (F : Type*) [Field F] (N : ℕ) where
  /-- `f^λ = dim S^λ`. -/
  dim : Shape N → ℕ
  /-- The matrix representation `ρ_λ : S_N → GL_{f^λ}(F)`. -/
  rho : (lam : Shape N) → Perm (Fin N) →* Matrix (Fin (dim lam)) (Fin (dim lam)) F
  /-- (F2) Wedderburn isomorphism `F[S_N] ≅ ∏_λ Mat_{f^λ}(F)`. -/
  wedderburn : Function.Bijective
    (fun (a : GrpAlg F N) (lam : Shape N) => MonoidAlgebra.lift F _ (Perm (Fin N)) (rho lam) a)
  /-- (F2) Fourier inversion `a(σ) = ∑_λ (f^λ/N!) tr(ρ_λ(σ⁻¹) ρ_λ(a))`. -/
  fourier : ∀ (a : GrpAlg F N) (σ : Perm (Fin N)),
    a.coeff σ = ∑ lam : Shape N, ((dim lam : F) / (N.factorial : F)) *
      trace (rho lam σ⁻¹ * MonoidAlgebra.lift F _ (Perm (Fin N)) (rho lam) a)
  /-- (T1) Young basis `{v_T}` with Jucys–Murphy eigenvalues `J_k v_T = c_T(k) v_T`. -/
  youngBasis : ∀ lam : Shape N, ∃ b : Module.Basis (SYT lam) F (Fin (dim lam) → F),
    ∀ (T : SYT lam) (k : Fin N),
      MonoidAlgebra.lift F _ (Perm (Fin N)) (rho lam) (jucysMurphy F k) *ᵥ b T = ((T.content k : ℤ) : F) • b T
  /-- (F7) Sign twist `S^{λ'} ≅ S^λ ⊗ sgn`. -/
  signTwist : ∀ lam : Shape N, ∃ Γ : (Fin (dim lam.conjugate) → F) ≃ₗ[F] (Fin (dim lam) → F),
    ∀ (σ : Perm (Fin N)) (v : Fin (dim lam.conjugate) → F),
      Γ (rho lam.conjugate σ *ᵥ v) = ((Perm.sign σ : ℤ) : F) • (rho lam σ *ᵥ Γ v)

namespace YoungSystem

variable {F : Type*} [Field F] {N : ℕ} (Y : YoungSystem F N)

/-- `ρ_λ` extended linearly to `F[S_N]`. -/
def rhoAlg (lam : Shape N) : GrpAlg F N →ₐ[F] Matrix (Fin (Y.dim lam)) (Fin (Y.dim lam)) F :=
  MonoidAlgebra.lift F _ (Perm (Fin N)) (Y.rho lam)

/-- The isotypic block `I_λ`: elements annihilated by `ρ_μ` for all `μ ≠ λ`. -/
def block (lam : Shape N) : Submodule F (GrpAlg F N) :=
  ⨅ (mu : Shape N) (_ : mu ≠ lam), LinearMap.ker (Y.rhoAlg mu).toLinearMap

/-- `⊕_{λ ∈ S} I_λ` for a set `S` of shapes. -/
def blockSum (S : Set (Shape N)) : Submodule F (GrpAlg F N) :=
  ⨆ lam ∈ S, Y.block lam

/-- `A = ⊕_{ℓ(λ) ≤ n} I_λ`. -/
def rowSum (n : ℕ) : Submodule F (GrpAlg F N) :=
  Y.blockSum {lam | lam.numRows ≤ n}

/-- `A' = ⊕_{λ_1 ≤ n} I_λ`. -/
def colSum (n : ℕ) : Submodule F (GrpAlg F N) :=
  Y.blockSum {lam | lam.firstRow ≤ n}

/-- `B_n = B_n^{(N)} = ⊕_{λ ⊆ (n^n)} I_λ`. -/
def boxSum (n : ℕ) : Submodule F (GrpAlg F N) :=
  Y.blockSum {lam | lam.InBox n}

end YoungSystem

/-! ### Cited hypothesis 2: Frobenius' theorem on `A_N`-splitting over `ℂ` (`AlternatingSplit`) -/

/-- `V` is an `A_N`-invariant subspace of `S^λ`. -/
def IsAltInvariant {N : ℕ} (Y : YoungSystem ℂ N) (lam : Shape N) (V : Submodule ℂ (Fin (Y.dim lam) → ℂ)) : Prop :=
  ∀ σ : Perm (Fin N), Perm.sign σ = 1 → ∀ v ∈ V, Y.rho lam σ *ᵥ v ∈ V

/-- `Φ` commutes with `ρ_λ(σ)` for every even `σ ∈ A_N`. -/
def IsAltEquivariant {N : ℕ} (Y : YoungSystem ℂ N) (lam : Shape N) (Φ : Matrix (Fin (Y.dim lam)) (Fin (Y.dim lam)) ℂ) : Prop :=
  ∀ σ : Perm (Fin N), Perm.sign σ = 1 → Φ * Y.rho lam σ = Y.rho lam σ * Φ

/-- The splitting `Res_{A_N} S^λ = V₊ ⊕ V₋` into two irreducible non-isomorphic `A_N`-modules [JK81 §2.5]. -/
structure AltDecomp {N : ℕ} (Y : YoungSystem ℂ N) (lam : Shape N) where
  Vp : Submodule ℂ (Fin (Y.dim lam) → ℂ)
  Vm : Submodule ℂ (Fin (Y.dim lam) → ℂ)
  compl : IsCompl Vp Vm
  inv_p : IsAltInvariant Y lam Vp
  inv_m : IsAltInvariant Y lam Vm
  ne_bot_p : Vp ≠ ⊥
  ne_bot_m : Vm ≠ ⊥
  irred_p : ∀ W : Submodule ℂ (Fin (Y.dim lam) → ℂ), W ≤ Vp → IsAltInvariant Y lam W → W = ⊥ ∨ W = Vp
  irred_m : ∀ W : Submodule ℂ (Fin (Y.dim lam) → ℂ), W ≤ Vm → IsAltInvariant Y lam W → W = ⊥ ∨ W = Vm
  noniso_pm : ∀ Φ : Matrix (Fin (Y.dim lam)) (Fin (Y.dim lam)) ℂ, IsAltEquivariant Y lam Φ →
    (∀ v ∈ Vm, Φ *ᵥ v = 0) → (∀ v ∈ Vp, Φ *ᵥ v ∈ Vm) → Φ = 0
  noniso_mp : ∀ Φ : Matrix (Fin (Y.dim lam)) (Fin (Y.dim lam)) ℂ, IsAltEquivariant Y lam Φ →
    (∀ v ∈ Vp, Φ *ᵥ v = 0) → (∀ v ∈ Vm, Φ *ᵥ v ∈ Vp) → Φ = 0

/-- `AltDecomp` together with Frobenius' character equality `χ₊(σ) = χ₋(σ)` off cycle type `h(λ)` [JK81 Thm. 2.5.13]. -/
structure AltSplit {N : ℕ} (Y : YoungSystem ℂ N) (lam : Shape N) extends AltDecomp Y lam where
  frobenius : ∀ (σ : Perm (Fin N)) (hσ : Perm.sign σ = 1), σ.partition.parts ≠ lam.diagonalHooks →
    LinearMap.trace ℂ Vp ((Matrix.mulVecLin (Y.rho lam σ)).restrict (inv_p σ hσ)) =
      LinearMap.trace ℂ Vm ((Matrix.mulVecLin (Y.rho lam σ)).restrict (inv_m σ hσ))

/-- Frobenius' `A_N`-splitting hypothesis for `Y : YoungSystem ℂ N`: every self-conjugate shape `λ ⊢ N`
(`N ≥ 2`) admits an `AltSplit`. Passed as an explicit typed hypothesis rather than a custom axiom. -/
def AlternatingSplit {N : ℕ} (Y : YoungSystem ℂ N) : Prop :=
  ∀ lam : Shape N, lam.conjugate = lam → 2 ≤ N → Nonempty (AltSplit Y lam)

/-! ### Matrix invariants and cited hypothesis 3 (`ProcesiFormanekHyp`) -/

/-- Polynomials in the `k n²` entries of a `k`-tuple of `n × n` matrices over `F`. -/
abbrev MatPoly (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  MvPolynomial (Fin k × Fin n × Fin n) F

/-- The coordinate vector `(i, a, b) ↦ (X_i)_{a b}` of a `k`-tuple of `n × n` matrices. -/
def tupleCoords {F : Type*} [Field F] {n k : ℕ} (X : Fin k → Matrix (Fin n) (Fin n) F) :
    Fin k × Fin n × Fin n → F :=
  fun v => X v.1 v.2.1 v.2.2

/-- A polynomial `p ∈ MatPoly F n k` is invariant under simultaneous conjugation by `GL_n(F)`. -/
def IsConjInvariant {F : Type*} [Field F] {n k : ℕ} (p : MatPoly F n k) : Prop :=
  ∀ (g : GL (Fin n) F) (X : Fin k → Matrix (Fin n) (Fin n) F),
    MvPolynomial.eval (tupleCoords (fun i => (g : Matrix (Fin n) (Fin n) F) * X i * ((g⁻¹ : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F))) p = MvPolynomial.eval (tupleCoords X) p

/-- The set of simultaneous-conjugation polynomial invariants of `k`-tuples of `n × n` matrices over `F`. -/
def matInvariants (F : Type*) [Field F] (n k : ℕ) : Set (MatPoly F n k) :=
  {p | IsConjInvariant p}

/-- The generic matrix `x_i` whose `(a, b)` entry is `X_{(i, a, b)}`. -/
def genericMatrix (F : Type*) [Field F] (n k : ℕ) (i : Fin k) : Matrix (Fin n) (Fin n) (MatPoly F n k) :=
  Matrix.of fun a b => MvPolynomial.X (i, a, b)

/-- The trace polynomial `tr(x_{i_1} ⋯ x_{i_r})` for a word `w = [i_1, …, i_r]`. -/
def tracePoly (F : Type*) [Field F] (n k : ℕ) (w : List (Fin k)) : MatPoly F n k :=
  Matrix.trace (w.map (genericMatrix F n k)).prod

/-- The set of trace polynomials `tr(x_{i_1} ⋯ x_{i_r})` with `1 ≤ r ≤ m`. -/
def tracePolys (F : Type*) [Field F] (n k m : ℕ) : Set (MatPoly F n k) :=
  {p | ∃ w : List (Fin k), 1 ≤ w.length ∧ w.length ≤ m ∧ tracePoly F n k w = p}

/-- Cited hypothesis 3: the Procesi–Formanek generation inclusion for matrix invariants over an
algebraically closed field `K` of characteristic 0 [Pr76 Thm. 3.3; Fo86 Thm. 6; Dr95 Thms. 5.3, 5.6].
Passed as an explicit typed hypothesis rather than a custom axiom; the reverse inclusion and descent
from `AlgebraicClosure F` to `F` are proved in Lean. -/
def ProcesiFormanekHyp (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (n k m : ℕ) : Prop :=
  1 ≤ n → 1 ≤ k → 1 ≤ m → firstLettersProd K m ∈ TIdeal K n →
    matInvariants K n k ⊆ (Algebra.adjoin K (tracePolys K n k m) : Set (MatPoly K n k))


/-! ### Compared theorems of paper v2 (20 statements: 4 unconditional, 16 conditional on typed hypotheses) -/

/-- **Subsection 1.1 (T-ideal / nil-algebra equivalence; cf. Section 2.1 (F0))** (unconditional): for `n, m ≥ 1`
and any field `F` of characteristic 0, `x_1 ⋯ x_m ∈ T(x^n)` iff every non-unital associative `F`-algebra
(in the same universe as `F`) satisfying `x^n = 0` satisfies `x_1 ⋯ x_m = 0`. -/
theorem F0_Ro22 (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    firstLettersProd F m ∈ TIdeal F n ↔
      ∀ (R : Type u) [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R],
        (∀ x : R, nuPow x n = 0) → ∀ xs : Fin m → R, tupleProd m xs = 0 := by sorry

/-- **Corollary 1.1 modeling** (unconditional): over any field `F` of characteristic 0 (hence infinite),
evaluation of `MatPoly F n k` on `k`-tuples of `n × n` matrices is injective. -/
theorem cor_1_1_polyfun (F : Type u) [Field F] [CharZero F] (n k : ℕ) :
    Function.Injective fun (p : MatPoly F n k) (X : Fin k → Matrix (Fin n) (Fin n) F) =>
      MvPolynomial.eval (tupleCoords X) p := by sorry

/-- **Lemma 3.1 shape fact** (unconditional): every partition of `n²` fitting in the `n × n` box has
shape `(n^n)`. -/
theorem lem_3_1_square (n : ℕ) (lam : Shape (n ^ 2)) (h : lam.InBox n) :
    lam.parts = Multiset.replicate n n := by sorry

/-- **Lemma 4.3 shape fact** (unconditional): for `n ≥ 2`, every partition of `n² - 1` fitting in the
`n × n` box is self-conjugate (`λ' = λ`). -/
theorem lem_4_3_selfconj (n : ℕ) (hn : 2 ≤ n) (lam : Shape (n ^ 2 - 1)) (h : lam.InBox n) :
    lam.conjugate = lam := by sorry

/-- **Proposition 2.1 (exact dimension)** (given `Y : YoungSystem F (m + 1)`): for `n, m ≥ 1` (strengthening
the paper's `m ≥ n`) and any field `F` of characteristic 0,
`dim W_{n,m} + dim(C_{m+1} ∩ B_n^{(m+1)}) = m!`. -/
theorem prop_2_1 (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Y : YoungSystem F (m + 1)) :
    Module.finrank F (multilinIdentities F n m) +
      Module.finrank F (cycleSpan F (m + 1) ⊓ Y.boxSum n : Submodule F (GrpAlg F (m + 1))) =
      m.factorial := by sorry

/-- **Proposition 2.1 (T-ideal criterion)** (given `Y : YoungSystem F (m + 1)`): for `n, m ≥ 1` (strengthening
the paper's `m ≥ n`) and any field `F` of characteristic 0, `x_1 ⋯ x_m ∈ T(x^n)` iff
`C_{m+1} ∩ B_n^{(m+1)} = 0`. -/
theorem prop_2_1_iff (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Y : YoungSystem F (m + 1)) :
    firstLettersProd F m ∈ TIdeal F n ↔ cycleSpan F (m + 1) ⊓ Y.boxSum n = ⊥ := by sorry

/-- **Proposition 2.1 (index criterion)** (given `Y : YoungSystem F (m + 1)` and `Y0 : YoungSystem F (n ^ 2 + 1)`):
for `n, m ≥ 1` (strengthening the paper's `m ≥ n`) and any field `F` of characteristic 0, `d(n) ≤ m` iff
`C_{m+1} ∩ B_n^{(m+1)} = 0`. -/
theorem prop_2_1_index (F : Type u) [Field F] [CharZero F] (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Y : YoungSystem F (m + 1)) (Y0 : YoungSystem F (n ^ 2 + 1)) :
    nhIndex F n ≤ m ↔ cycleSpan F (m + 1) ⊓ Y.boxSum n = ⊥ := by sorry

/-- **Remark 2.3 (Razmyslov's bound)** (given `Y : YoungSystem F (n ^ 2 + 1)`): for `n ≥ 1` and any field `F`
of characteristic 0, `x_1 ⋯ x_{n²} ∈ T(x^n)` and `d(n) ≤ n²`. -/
theorem rem_2_3_razmyslov (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 1 ≤ n)
    (Y : YoungSystem F (n ^ 2 + 1)) :
    firstLettersProd F (n ^ 2) ∈ TIdeal F n ∧ nhIndex F n ≤ n ^ 2 := by sorry

/-- **Lemma 3.1** (given `Y : YoungSystem F (n ^ 2)`): for `n ≥ 2` and any field `F` of characteristic 0,
`C_{n²} ∩ B_n^{(n²)} = 0`. -/
theorem lem_3_1 (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2)) :
    cycleSpan F (n ^ 2) ⊓ Y.boxSum n = ⊥ := by sorry

/-- **Theorem A** (given `Y : YoungSystem F (n ^ 2)`): for every `n ≥ 2` and every field `F` of characteristic 0,
`x_1 ⋯ x_{n²-1} ∈ T(x^n)` and `d(n) ≤ n² - 1`. -/
theorem thm_A (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2)) :
    firstLettersProd F (n ^ 2 - 1) ∈ TIdeal F n ∧ nhIndex F n ≤ n ^ 2 - 1 := by sorry

/-- **Theorem A (algebra form)** (given `Y : YoungSystem F (n ^ 2)`): for every `n ≥ 2` and every field `F` of
characteristic 0, every non-unital associative `F`-algebra with `x^n = 0` for all `x` satisfies
`x_1 ⋯ x_{n²-1} = 0`. -/
theorem thm_A_algebra (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2))
    (R : Type*) [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R]
    (hnil : ∀ x : R, nuPow x n = 0) (xs : Fin (n ^ 2 - 1) → R) :
    tupleProd (n ^ 2 - 1) xs = 0 := by sorry

/-- **Lemma 4.1** (given `Y : YoungSystem F (n ^ 2 - 1)`): for `n ≥ 2`, any field `F` of characteristic 0
(generalizing the paper's `ℂ`), `λ = ν ⊆ (n^n)` of size `n² - 1`, and `f ∈ I_ν`, `f` vanishes on all
permutations with a fixed point iff `ρ_ν(f)` anticommutes with every star operator `ρ_ν(X^{(j)})`. -/
theorem lem_4_1 (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2 - 1))
    (lam : Shape (n ^ 2 - 1)) (hlam : lam.InBox n) (f : GrpAlg F (n ^ 2 - 1)) (hf : f ∈ Y.block lam) :
    (∀ σ : Perm (Fin (n ^ 2 - 1)), (∃ j, σ j = j) → f.coeff σ = 0) ↔
      ∀ j : Fin (n ^ 2 - 1),
        Y.rhoAlg lam f * Y.rhoAlg lam (starElem F j) =
          -(Y.rhoAlg lam (starElem F j) * Y.rhoAlg lam f) := by sorry

/-- **Lemma 4.2** (given `Y : YoungSystem F (n ^ 2 - 1)`): for `n ≥ 2`, any field `F` of characteristic 0
(generalizing the paper's `ℂ`), and `λ = ν ⊆ (n^n)` of size `n² - 1`, every matrix commuting with all star
operators `ρ_ν(X^{(j)})` is a scalar multiple of the identity. -/
theorem lem_4_2 (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) (Y : YoungSystem F (n ^ 2 - 1))
    (lam : Shape (n ^ 2 - 1)) (hlam : lam.InBox n)
    (Z : Matrix (Fin (Y.dim lam)) (Fin (Y.dim lam)) F)
    (hZ : ∀ j : Fin (n ^ 2 - 1), Z * Y.rhoAlg lam (starElem F j) =
      Y.rhoAlg lam (starElem F j) * Z) :
    ∃ c : F, Z = c • 1 := by sorry

/-- **Remark 4.4 / Section 1.2** (given `Y3 : YoungSystem F 3` and `Y4 : YoungSystem F 4`):
over any field `F` of characteristic 0, `d(2) = 3`. -/
theorem rem_4_4_index (F : Type u) [Field F] [CharZero F] (Y3 : YoungSystem F 3) (Y4 : YoungSystem F 4) :
    nhIndex F 2 = 3 := by sorry

/-- **Lemma 4.3** (given `Y : YoungSystem ℂ (n ^ 2 - 1)` and `hsplit : AlternatingSplit Y`): for every
`n ≥ 3`, `C_{n²-1} ∩ B_n^{(n²-1)} = 0` over `ℂ`. -/
theorem lem_4_3 (n : ℕ) (hn : 3 ≤ n) (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y) :
    cycleSpan ℂ (n ^ 2 - 1) ⊓ Y.boxSum n = ⊥ := by sorry

/-- **Theorem B** (given `Y : YoungSystem ℂ (n ^ 2 - 1)` and `hsplit : AlternatingSplit Y`): for every
`n ≥ 3` and every field `F` of characteristic 0, `x_1 ⋯ x_{n²-2} ∈ T(x^n)` and `d(n) ≤ n² - 2`. -/
theorem thm_B (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 3 ≤ n)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y) :
    firstLettersProd F (n ^ 2 - 2) ∈ TIdeal F n ∧ nhIndex F n ≤ n ^ 2 - 2 := by sorry

/-- **Theorem B (algebra form)** (given `Y : YoungSystem ℂ (n ^ 2 - 1)` and `hsplit : AlternatingSplit Y`):
for every `n ≥ 3` and every field `F` of characteristic 0, every non-unital associative `F`-algebra with
`x^n = 0` for all `x` satisfies `x_1 ⋯ x_{n²-2} = 0`. -/
theorem thm_B_algebra (F : Type u) [Field F] [CharZero F] (n : ℕ) (hn : 3 ≤ n)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y)
    (R : Type*) [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R]
    (hnil : ∀ x : R, nuPow x n = 0) (xs : Fin (n ^ 2 - 2) → R) :
    tupleProd (n ^ 2 - 2) xs = 0 := by sorry

/-- **Abstract / Section 1 consequence (`d(6) ≤ 34`)** (given `Y : YoungSystem ℂ 35` and
`hsplit : AlternatingSplit Y`): over any field `F` of characteristic 0, `x_1 ⋯ x_{34} ∈ T(x^6)` and
`d(6) ≤ 34`. -/
theorem intro_d6 (F : Type u) [Field F] [CharZero F] (Y : YoungSystem ℂ 35) (hsplit : AlternatingSplit Y) :
    firstLettersProd F 34 ∈ TIdeal F 6 ∧ nhIndex F 6 ≤ 34 := by sorry

/-- **Corollary 1.1 (matrix invariants)** (given `Y : YoungSystem ℂ (n ^ 2 - 1)`,
`hsplit : AlternatingSplit Y`, and `hPF : ProcesiFormanekHyp (AlgebraicClosure F) n k (n ^ 2 - 2)`):
for every `n ≥ 3`, `k ≥ 1`, and field `F` of characteristic 0, the algebra of simultaneous-conjugation
polynomial invariants of `k`-tuples of `n × n` matrices is generated by traces of degree `1 ≤ r ≤ n² - 2`. -/
theorem cor_1_1 (F : Type u) [Field F] [CharZero F] (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y)
    (hPF : ProcesiFormanekHyp (AlgebraicClosure F) n k (n ^ 2 - 2)) :
    matInvariants F n k = (Algebra.adjoin F (tracePolys F n k (n ^ 2 - 2)) : Set (MatPoly F n k)) := by sorry

/-- **Corollary 1.1 (literally on polynomial functions)** (given `Y : YoungSystem ℂ (n ^ 2 - 1)`,
`hsplit : AlternatingSplit Y`, and `hPF : ProcesiFormanekHyp (AlgebraicClosure F) n k (n ^ 2 - 2)`):
for every `n ≥ 3`, `k ≥ 1`, and field `F` of characteristic 0, every simultaneous-conjugation invariant
polynomial function on `k`-tuples of `n × n` matrices lies in the `F`-algebra generated by trace
functions of length `1 ≤ r ≤ n² - 2`. -/
theorem cor_1_1_functions (F : Type u) [Field F] [CharZero F] (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (Y : YoungSystem ℂ (n ^ 2 - 1)) (hsplit : AlternatingSplit Y)
    (hPF : ProcesiFormanekHyp (AlgebraicClosure F) n k (n ^ 2 - 2))
    (f : (Fin k → Matrix (Fin n) (Fin n) F) → F)
    (hpoly : ∃ p : MatPoly F n k, ∀ X, f X = MvPolynomial.eval (tupleCoords X) p)
    (hinv : ∀ (g : GL (Fin n) F) X, f (fun i => (g : Matrix (Fin n) (Fin n) F) * X i *
      ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) = f X) :
    f ∈ Algebra.adjoin F {t | ∃ w : List (Fin k), 1 ≤ w.length ∧ w.length ≤ n ^ 2 - 2 ∧
      t = fun X => Matrix.trace (w.map X).prod} := by sorry

end NagataHigman

end
