import GeneralDeltaIP.TerminalAssign.Results
import GeneralDeltaIP.TerminalParity.Board
import GeneralDeltaIP.TerminalFuse.Results

/-! # Reducing parity boards to marked sources

Identification removes a source. Deletion leaves the source set unchanged
and reduces the number of arcs. Both steps preserve the marks and admit
a lift of the resulting placement.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations ParityBoard
open scoped Classical

private theorem place {V : Type} [Fintype V]
    {U T J : Set V} {N : V → Set V} {z : Bits V} (b : Board U T J N z) :
    ∃ g, Placed U T J N z g := by
  by_cases done : U ⊆ J
  · exact lastAssign U N T J z b done
  obtain ⟨u,hu,nj⟩ := Set.not_subset.mp done
  obtain ⟨v,hv,ne⟩ := neighbor b hu
  rcases cutFuse U N u v b.slack hu (b.loops u hu nj) hv ne with del|merge
  · obtain ⟨g,p⟩ := place (cut b ne del)
    exact ⟨g,restore p⟩
  obtain ⟨g,p⟩ := place (fuse b hu nj hv ne merge)
  exact ⟨_,unfuse U N T J z u v g b hu hv ne p⟩
termination_by (U.ncard, ∑ x, (N x).ncard)
decreasing_by
  · exact Prod.Lex.right _ (fewer hv)
  · exact Prod.Lex.left _ _ (Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun le ↦ (le hu).2 rfl⟩)

theorem parityCells : ParityCells := by
  intro V _ U N T J z board
  exact place board

end GroupOptimization.GeneralDeltaIP.Terminal
