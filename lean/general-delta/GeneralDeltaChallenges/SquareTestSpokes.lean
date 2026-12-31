import GeneralDeltaChallenges.SquareTestFaces
import GeneralDeltaChallenges.PrefixRank

/-! # Grounding the first spoke -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def front (i : Fin (n+2)) : Bits (Rim n) := fun t ↦ if t.val < i.val then 1 else 0

def prepare (M : J → Bits (Fin (n+2))) : J ⊕ Fin (n+2) → Bits (Rim n) :=
  Sum.elim (fun j ↦ transpose front (M j)) front

def PrefixValue : Prop :=
  ∀ {n : ℕ} (x : Bits (Grid.Vertex (n+1))) (i : Fin (n+2)),
    front i ⬝ᵥ (Grid.difference (n+1) x ∘ rimEdge) = x (i,0) + x (0,0)

def Ground : Prop :=
  ∀ {n : ℕ} {J : Type} (M : J → Bits (Fin (n+2))),
    extracts (wheel M) (around (prepare M))

def Prepared : Prop :=
  ∀ {n k : ℕ} {J : Type} [Fintype J] (M : J → Bits (Fin (n+2))),
    limited (wheel M) k → limited (around (prepare M)) k

def RecoverTop : Prop :=
  ∀ {n : ℕ} {J : Type} (M : J → Bits (Fin (n+2))),
    PrefixTest.containsAll (fun j ↦ prepare M j ∘ slot 0) ∧
    ∀ j (i : Fin n), PrefixTest.adjacent n (prepare M (.inl j) ∘ slot 0) i = M j i.succ.castSucc

def TopChanges : Prop :=
  ∀ {n k : ℕ} {J : Type} [Fintype J] (P : J → Bits (Rim n)),
    PrefixTest.containsAll (fun j ↦ P j ∘ slot 0) → CyclicTest.good (n := 4*n+3) P k →
      editRows (fun j ↦ PrefixTest.adjacent n (P j ∘ slot 0)) Set.univ
        (k + PrefixTest.exceptions k)

def RestoreEnds : Prop :=
  ∀ {n k : ℕ} {J : Type} [Fintype J] (M : J → Bits (Fin (n+2))),
    editRows (fun j ↦ PrefixTest.adjacent n (prepare M j ∘ slot 0)) Set.univ k →
      editRows M Set.univ (k+2)

def SpokesOfPerimeter : Prop := Perimeter → Spokes

end GroupOptimization.GeneralDeltaIP.SquareTest
