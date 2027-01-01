import GeneralDeltaChallenges.PathPlacement
import GeneralDeltaChallenges.EnvelopeRecovery

/-! # B.Q, polynomial assembly from part trees in vertex profiles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathCube PathPlacement BinaryCode PathTest
open scoped Classical

namespace Assembly

variable {r n k p : ℕ}

abbrev Mat (r n : ℕ) := Matrix (Fin r) (Fin n) (ZMod 2)

/-- D carries corrected internal paths and uncorrected crossing columns.
Discarded axes are absent from all part trees. A,C encode internal
paths as (0,path) and crossing
columns as their two prescribed flag vertices, padded by zero. -/
structure Data (D A C : Mat r n) (P : Plan n k p)
    (B : Fin p → Finset (Fin r)) (X : Fin p → Finset (Bits r)) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  tree : ∀ i, Shape (B i) (X i)
  inside : ∀ j ∈ P.inner, A.col j = 0 ∧ C.col j = D.col j ∧
    (D.col j = 0 ∨ ∃ i, link (X i) (D.col j))
  flags : ∀ j ∉ P.inner, A.col j ∈ X (P.left (P.group j)) ∧
    C.col j ∈ X (P.right (P.group j)) ∧ P.left (P.group j) ≠ P.right (P.group j)
  domain : ∀ j l, P.same j l →
    supported (B (P.left (P.group j)) ∪ B (P.right (P.group j))) (D.col j - D.col l)
  paths : ∀ j l, P.same j l →
    A.col j - A.col l = keep (B (P.left (P.group j))) (D.col j - D.col l) ∧
    C.col j - C.col l = keep (B (P.right (P.group j))) (D.col j - D.col l)

def src (A C : Mat r n) := Value.pair (SignTable.source C) (matrix A)

end Assembly

open Astra.Regular.Assembly

/-- The same program works for any number k of parcels and p of parts.
Only the two profile arrays are needed as machine input. -/
def AssemblyBound : Prop :=
  ∃ (q : ICode) (a b : ℕ), ∀ {r n k p : ℕ} (F D A C : Mat r n)
    (P : Plan n k p) (B : Fin p → Finset (Fin r)) (X : Fin p → Finset (Bits r))
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (z : ℕ),
    Binary.codimSum V (space F) ≤ z → good F D P → Data D A C P B X →
    Runs q a b (r+n) (src A C) (fun y ↦
      ∃ w, Envelope.accepted V (z+2*k) w ∧ y = withResult w)

end GroupOptimization.GeneralDeltaIP.Astra.Regular
