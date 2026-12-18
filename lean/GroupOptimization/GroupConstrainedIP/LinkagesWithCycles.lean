import GroupOptimization.BorderRank.Main

/-!
# Theorem 7.1. Cut theorem for linkages with cycles
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GainGraphs

/-- Theorem 7.1 (Cut theorem for linkages with cycles).
For a finite directed multigraph labelled in a finite abelian group of order d ≥ 2, suppose a
gain is missing from all A-to-B linkages with cycles using at most d − 1 paths. Deleting at most
2(d − 2) vertices puts all remaining A-to-B walk gains in the kernel of one nontrivial character. -/
theorem linkagesWithCycles {V E G : Type*} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]
    (D : GainMultidigraph V E G) (A B : Finset V) (_hd : 2 ≤ Fintype.card G)
    (h : ∃ ρ, Wall.Missing D A B ρ) :
    ∃ (X : Finset V) (χ : AddChar G ℂ), X.card ≤ 2 * (Fintype.card G - 2) ∧ χ ≠ 1 ∧
      ∀ W : Walk D, W.start ∈ A → W.finish ∈ B → W.Avoids X → χ W.gain = 1 := by
  obtain ⟨ρ,hρ⟩ := h
  obtain ⟨X,χ,ne,_,_,size,walks⟩ := Wall.BorderRank.open_packings hρ
  exact ⟨X,χ,size,ne,walks⟩

end GroupConstrainedIP

end GroupOptimization
