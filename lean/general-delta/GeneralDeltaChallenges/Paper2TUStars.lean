import GroupOptimization.Statements.StarRefinement

/-! # Lemma 2.11, noncrossing cuts and cographic star refinement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open StarRefinement IntegerTape

/-- Any two distinct links realized by stars in the same cographic bag
have distinct centers and no edge between them. Existence and coherent
orientation of the stars are part of `StarOutput`. -/
def SeparatedCenters (T : SumTree) : Prop :=
  ∀ b ∈ T.bags, ∀ {v : ℕ} (H : Graph v b.edges), b.rep = .cographic v H →
    ∀ l ∈ T.links, l.incident b.id → l.keys.length = 3 →
    ∀ k ∈ T.links, k.incident b.id → k.keys.length = 3 → l ≠ k →
    ∀ c d : Fin v,
      b.label ⁻¹' l.labels = {i | H.tail i = c ∨ H.head i = c} →
      b.label ⁻¹' k.labels = {i | H.tail i = d ∨ H.head i = d} →
      c ≠ d ∧ ∀ i, ¬ sameEnds (H.tail i) (H.head i) c d

def refineInput (n : ℕ) (T : SumTree) :=
  initial [(T.encode n).length] [T.encode n]

/-- The time and width budgets include the explicit input tree and the
emitted coordinates. `Refinement` bounds splits by the initial number of
cographic triangle incidences and charges at most two bags and twelve
occurrences per split. It records each step on the algorithm's trace. -/
def RefineStars : Prop :=
  ∃ (p : Program) (C d : ℕ), OracleFree p ∧
    ∀ (n r : ℕ) (A : Polyhedra.Mat ℤ r n) (M : Matroid (Fin n)) (T : SumTree),
      T.decomposes A M → T.inputPromise →
      let bound := C * (1 + RationalTape.entriesSize (T.encode n)) ^ d
      ∃ t y U, Executes p (refineInput n T) t y ∧ Within (refineInput n T) t bound bound ∧
        y.result = ([], U.encode n) ∧ U.decomposes A M ∧
        Refinement n T U (Checkpoint n p (refineInput n T) t) ∧ SeparatedCenters U

def NoncrossingAndStars : Prop := Noncrossing ∧ RefineStars

end GroupOptimization.GeneralDeltaIP.Paper.S2
