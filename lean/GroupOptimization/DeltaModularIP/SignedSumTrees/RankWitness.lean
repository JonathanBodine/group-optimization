import GroupOptimization.DeltaModularIP.SignedSumTrees.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

/-- Lemma B.20 (A rank witness). Every simple three-connected regular matroid outside
the graphic, cographic and R₁₀ cases has a cut of connectivity two with both ranks
at least four. -/
theorem rankWitness {E : Type} [Fintype E] (M : Matroid E) (hs : Simple M)
    (hc : ThreeConnectedMatroid M) (hr : RegularMatroid M)
    (hg : ¬ Graphic M) (hco : ¬ Graphic M.dual) (h₁₀ : ¬ IsR₁₀ M) :
    ∃ X ⊆ M.E, connectivity M X = 2 ∧ 4 ≤ r M X ∧ 4 ≤ r M (M.E \ X) := by
  obtain ⟨X, ⟨⟨hX, _⟩, hconn⟩, hleft, hright⟩ :=
    TableauTests.main.2.2.2 E M hr hs hc.2 hg hco h₁₀
  exact ⟨X, hX, Nat.add_right_cancel hconn, hleft, hright⟩

end GroupOptimization.DeltaModularIP
end
