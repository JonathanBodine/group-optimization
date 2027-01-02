module

public import Challenges.DeltaModularIP.Shared.Reduction

/-!
# Equivalent forms of the readout and designation conditions

The span of attainable words of weight at most two is contained in the attainable space.
Thus equality of these spaces amounts to the inclusion in `GraphicReadouts.PairSpanned`.
The binary sum of an output is its weight modulo two. Restricting an output basis to its
output labels identifies the bijective projections below with `GraphicReadouts.OutputBases`.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.BinaryReduction

open Module Function
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned

variable {E O : Type}

/-- Theorem 6.8 (Graphic readout). All output weights are even. -/
def EvenRelation (S : ReadoutRelation E O) : Prop :=
  ∀ x ∈ S, Even (GraphicReadouts.weight (x ∘ Sum.inr))

/-- Theorem 6.8. t(S) takes the largest dimension of a section with three disjoint
output bases. Pins can be physical or output positions. -/
def witnessDimension (S : ReadoutRelation E O) : ℕ :=
  sSup {r | ∃ (Y : Set (E ⊕ O)) (B : Fin 3 → Set O), Pairwise (Disjoint on B) ∧
    (∀ i, Bijective (fun x : pinned S Y ↦ fun o : B i ↦ x.val (.inr o.val))) ∧
    finrank (ZMod 2) (pinned S Y) = r}

end GroupOptimization.DeltaModularIP.BinaryReduction

namespace GroupOptimization.DeltaModularIP.Reduction

variable {E : Type}

/-- Appendix B.5.1 and Theorem 6.6. Restrict the designation to the applicable cuts
before switching from an inclusive to a strict order bound. -/
theorem Designation.restrict {V : BinarySpace E} {ν : ℕ} {small : Set E → Prop}
    (h : Designation V ν small) (symm : ∀ X, conn V Xᶜ = conn V X) :
    BinaryReduction.SmallSideDesignation V (ν + 1) (fun X ↦ conn V X ≤ ν ∧ small X) where
  order _ hx := Nat.lt_succ_of_le hx.1
  orient X hx := by
    have le := Nat.le_of_lt_succ hx
    simp only [symm X, le, true_and, h.orient X le]
  single e he := ⟨Nat.le_of_lt_succ he, h.single e⟩
  avoid X Y Z hx hy hz := h.avoid X Y Z hx.1 hy.1 hz.1 hx.2 hy.2 hz.2

end GroupOptimization.DeltaModularIP.Reduction
