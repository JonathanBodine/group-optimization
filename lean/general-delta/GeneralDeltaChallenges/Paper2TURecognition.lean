import GeneralDeltaChallenges.SignProgram
import GroupOptimization.Statements.TreePaths

/-! # Lemma 2.8, Camion signing and constructive network recognition

The signing program returns its ternary matrix even on failure. For signed
paths we use a fixed binary multitape machine. Each tape symbol is one bit,
each step moves a head by at most one position, and the endpoint labels lie
in `Fin (r + 1)`. No unit-cost operations on large integers are needed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Polyhedra TreePaths

/-- Equality modulo two with the same binary input, expressed via a common
reduction. Every unit of the integers amounts to a possible sign. -/
def UniqueTUSigning : Prop :=
  ∀ {r s : ℕ} (A B : Mat ℤ r s), TotallyUnimodular A → TotallyUnimodular B →
    A.map (Int.castRingHom (ZMod 2)) = B.map (Int.castRingHom (ZMod 2)) →
      ∃ (u : Fin r → ℤˣ) (v : Fin s → ℤˣ), ∀ i j, B i j = (u i : ℤ) * A i j * (v j : ℤ)

/-- The rejection bit may be followed by a record. Acceptance returns all
ordered endpoints in the input row and column orders, with repetitions. -/
def PathAnswer {r s : ℕ} (M : Mat ℤ r s) (o : Output) : Prop :=
  (¬ Realizable M ∧ ∃ w, o = (false :: w, [])) ∨
  ∃ (T : TreeEdges r) (P : ColumnPairs r s),
    T.Tree ∧ pathMatrix T P = M ∧ o = ([true], endpoints T P)

def SignedTreePaths : Prop :=
  ∃ (b : BitMachine) (C d : ℕ), ∀ (r s : ℕ) (M : Mat ℤ r s),
    (∀ i j, Ternary (M i j)) → ∃ o,
      b.returns (inputBits M) (outputBits o) (C * (1 + r + s) ^ d) ∧ PathAnswer M o

/-- Lemma 2.8, both algorithms and uniqueness. -/
def CamionAndNetwork : Prop :=
  (SignTable.Program ∧ SignTable.Signing ∧ UniqueTUSigning) ∧ SignedTreePaths

end GroupOptimization.GeneralDeltaIP.Paper.S2
