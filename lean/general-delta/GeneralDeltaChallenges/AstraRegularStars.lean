import GeneralDeltaChallenges.AstraRegularCount

/-! # Refinement with explicit reduced cores for all marked bags -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open StarRefinement IntegerTape Paper.S2

/-- Relabelling the local slots or changing the graph does not affect
the signed list-sum description. The simple core has at least four
vertices and remains connected on deletion of any two. -/
def CoreTrace (b : Bag) :=
  ∃ (c : Bag) (K : Core c), Function.Injective c.label ∧ K.models ∧ b.labels = c.labels ∧
    ∀ x : ℕ → ℤ, b.allows x ↔ c.allows x

/-- B.19. Unmarked bags keep their entire records and can keep their
original matrices. New graph bags use the standard incidence or cycle
basis description of their integer kernels. -/
def Stars : Prop :=
  ∃ (p : Program) (C d : ℕ), OracleFree p ∧
    ∀ (n r : ℕ) (A : Polyhedra.Mat ℤ r n) (M : Matroid (Fin n)) (T : SumTree),
      T.decomposes A M → T.inputPromise →
      let bound := C * (1 + RationalTape.entriesSize (T.encode n)) ^ d
      ∃ t y U, Executes p (refineInput n T) t y ∧ Within (refineInput n T) t bound bound ∧
        y.result = ([], U.encode n) ∧ U.decomposes A M ∧
        Refinement n T U (Checkpoint n p (refineInput n T) t) ∧ SeparatedCenters U ∧
        (∀ b ∈ U.bags, U.marked b → CoreTrace b) ∧
        ∀ l ∈ U.links, l.keys.length < (U.leftShore l n).ncard ∧
          l.keys.length < (U.leftShore l n)ᶜ.ncard

end GroupOptimization.GeneralDeltaIP.Astra.Regular
