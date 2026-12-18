module

public import GroupOptimization.Wall.Characters

/-!
# Open packings and walk cuts

Paper II, Section 7.1. The quotient-by-zero instance of GainGraphs
has exactly the required path count and cut bound. The two
algebraic claims are stated in the original character coordinates.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Wall

open GainGraphs
open scoped Classical

variable {G V E : Type*} [AddCommGroup G] [Fintype G]
    {D : GainMultidigraph V E G} {A B : Finset V} {ρ : G}

/-- No linkage of the allowed order together with any disjoint
cycle packing has total gain ρ. Both families may be empty. -/
def Missing (D : GainMultidigraph V E G) (A B : Finset V) (ρ : G) : Prop :=
  ∀ k ≤ Fintype.card G - 1, ∀ F : PathCycleFamily D k,
    F.linkage.starts ⊆ A → F.linkage.ends ⊆ B → F.totalGain ≠ ρ

theorem Missing.omits (h : Missing D A B ρ) :
    ExteriorOmits D A B (Fintype.card (G ⧸ (⊥ : AddSubgroup G)) - 1) ⊥ ρ := by
  rw [card_bottom]
  intro k hk F ha hb
  simpa [sub_eq_zero] using h k hk F ha hb

variable [Fintype V] [Fintype E]

/-- Claim 7.A, including k = 0. Tuples let us specify arbitrary
orders on the chosen row and column sets. -/
theorem minor_relation (h : Missing D A B ρ) (k : ℕ) (hk : k ≤ Fintype.card G - 1)
    (i : Fin k ↪ A) (j : Fin k ↪ B) :
    (∑ χ : AddChar G ℂ, fieldConst V E (χ (-ρ)) * (matrix D χ).det *
      ((ports D χ A B).submatrix i j).det) = 0 := by
  rw [← (characters G).sum_comp]
  simp only [matrix_eq,ports_eq]
  exact weightedMinors D ⊥ h.omits k (by rwa [card_bottom]) i j

end GroupOptimization.Wall
