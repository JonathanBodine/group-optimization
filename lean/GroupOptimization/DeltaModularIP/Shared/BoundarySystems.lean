module

public import Challenges.DeltaModularIP.Shared.BoundarySystems

/-! # Chart rows for boundary systems (Section 9.3) -/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

variable {E Θ : Type}

namespace Multigraph

variable {V : Type} {Γ : Multigraph V E}

/-- Lemma D.56 (Thickening arcs). Each edge joins the consecutive vertices of its step. -/
abbrev Path.follows (P : Γ.Path) := P.step

/-- Lemma D.55 (Contracting edges of disjoint cycles). Each edge joins its vertex to the next,
including the return to the start. -/
abbrev Cycle.follows (C : Γ.Cycle) := C.lists.joins

end Multigraph
end GroupOptimization.DeltaModularIP.DiskAmalgam
