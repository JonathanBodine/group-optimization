import GeneralDeltaChallenges.PathPlacement

/-! # The finite search for compatible placements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def tagList {n k : ℕ} (g : Fin n → Fin k) := Value.vec n fun j ↦ .idx (g j).val

def Plan.encode (P : Plan n k p) :=
  Value.pair (.pair (.mask P.inner) (tagList P.group)) (.pair (tagList P.left) (tagList P.right))

def input (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  Value.pair (SignTable.source D) P.encode

def reply (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (y : Value) :=
  (¬ possible D P ∧ y = noResult) ∨
    ∃ Y, solution D P Y ∧ y = withResult (matrix Y)

def Solve (k p : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
      Runs q d e (r+n) (input D P) (reply D P)

end GroupOptimization.GeneralDeltaIP.PathPlacement
