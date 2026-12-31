import GeneralDeltaChallenges.PathCube
import GeneralDeltaChallenges.ReachCode

/-! # Reading binary vertex profiles directly from a recognized tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

def position {r : ℕ} (T : TreeEdges r) (v : Fin (r+1)) : Bits r :=
  fun i ↦ if v ∈ PathHit.cuts T i then 1 else 0

def nodes {r : ℕ} (T : TreeEdges r) := univ.image (position T)

def Positions : Prop :=
  ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
    Shape univ (nodes T) ∧
    (∀ i, position T (T.head i) - position T (T.tail i) = oneBit i) ∧
    ∀ j, position T (P.head j) - position T (P.tail j) =
      ((pathMatrix T P).map (Int.castRingHom (ZMod 2))).col j

def PositionCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r : Ω → ℕ} {T : ∀ i, TreeEdges (r i)},
    SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)) →
    SP E (fun i ↦ .vec (r i+1) fun j ↦ BinaryCode.vector (position (T i) j))

end GroupOptimization.GeneralDeltaIP.PathCube
