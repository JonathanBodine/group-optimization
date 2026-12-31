import GeneralDeltaChallenges.SignRegular
import GeneralDeltaChallenges.SubdivisionPaths
import GroupOptimization.Statements.TreePaths

/-! # Binary path matrices and their realizations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def IsPath (A : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  ∃ (T : TreeEdges r) (P : ColumnPairs r n),
    T.Tree ∧ (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = A

def IsGraphic (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  ∃ (m : ℕ) (a z : Fin n → Fin m), U = tension (ZMod 2) a z

def PathSigning : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    IsPath A ↔ TreePaths.Realizable (SignTable.signed A)

def PathSpace : Prop :=
  ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
    Binary.rowSpace (pathMatrix T P) = tension (ZMod 2) P.tail P.head

def AtBasis : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    IsGraphic (BinaryCode.space A) ↔ IsPath (BinaryCode.basis A)

def points (a : Fin n → Fin m) := Value.vec n fun i ↦ .idx (a i).val

def encode (T : TreeEdges r) (P : ColumnPairs r n) :=
  Value.pair (.pair (points T.tail) (points T.head))
    (.pair (points P.tail) (points P.head))

def valid (A : Matrix (Fin r) (Fin n) (ZMod 2)) (z : Value) :=
  (¬ IsPath A ∧ z = noResult) ∨
    ∃ (T : TreeEdges r) (P : ColumnPairs r n), T.Tree ∧
      (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = A ∧ z = withResult (encode T P)

def Realize : Prop :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (valid A)

end GroupOptimization.GeneralDeltaIP.PathTest
