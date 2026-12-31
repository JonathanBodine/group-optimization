import GeneralDeltaChallenges.Replication

/-! # Disjoint coordinates and parallel extension

The first two operations of 3c3fa9d82f1120de. The two sides of a cut
can also be assembled on the original labels, as in c388fcad589b5103.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι κ : Type} [Field K]

/-- Independent choices of words on two disjoint sets of labels. -/
def directSum (U : Submodule K (ι → K)) (V : Submodule K (κ → K)) :
    Submodule K (ι ⊕ κ → K) :=
  U.comap (Replication.read K Sum.inl) ⊓ V.comap (Replication.read K Sum.inr)

/-- Reassemble two independent words on complementary shores. -/
def cutSum (S : Set ι) (U : Submodule K (S → K)) (V : Submodule K (↥(Sᶜ) → K)) :
    Submodule K (ι → K) :=
  U.comap (restrictCoords K S) ⊓ V.comap (restrictCoords K Sᶜ)

/-- The new coordinate copies the old coordinate at `i`. -/
def parallelExtension (U : Submodule K (ι → K)) (i : ι) :
    Submodule K (ι ⊕ Unit → K) :=
  Replication.copies U (Sum.elim id (fun _ ↦ i))

end GroupOptimization.GeneralDeltaIP.Binary
