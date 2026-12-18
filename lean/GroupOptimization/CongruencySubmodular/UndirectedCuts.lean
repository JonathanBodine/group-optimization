import GroupOptimization.FirstAppendices.SixCut
import GroupOptimization.CongruencySubmodular.Families

/-!
# Proposition A.2. Lower bound for undirected cuts
-/

noncomputable section
namespace GroupOptimization

namespace CongruencySubmodular

open Finset GroupSFM

/-- Proposition A.2 (Lower bound for undirected cuts). On 4579 vertices there is an
undirected s–t cut instance with nonnegative integer capacities where Enum(5) misses
every minimum cut whose source side must have size one modulo six. -/
theorem undirectedCuts :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 4579 ∧
      ∃ s t : V, s ≠ t ∧ ∃ edges : List (Undirected.Edge V),
        EnumerationFailsModSix (Undirected.sides s t) (Undirected.value edges) 1 := by
  obtain ⟨n,ne,edges,opt,miss⟩ := Witt.Cut.sixcut
  exact ⟨Witt.Cut.Node, inferInstance, inferInstance, n, Witt.Cut.s, Witt.Cut.t, ne,
    edges, enumerationFailure opt miss⟩

end CongruencySubmodular

end GroupOptimization
