module

public import GroupOptimization.Statements.BrambleWall
import all GroupOptimization.EP.BrambleDichotomy
import all GroupOptimization.Digraph.OrderedTraversalFence

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Spines

open BrambleWall DirectedPaths

variable {V : Type} {D : Digraph V}

public theorem hit [DecidableEq V] {ℬ : Finset (Finset V)}
    (br : SimpleIsIntersectingBramble D ℬ) (non : ℬ.Nonempty) :
    ∃ P : DirPath D, ∀ B ∈ ℬ, (B ∩ P.verts.toFinset).Nonempty :=
  hittingPath br non

public theorem strong {B : Finset V} (non : B.Nonempty)
    (joined : ∀ P : V → Prop, (∀ u ∈ B, ∀ v ∈ B, D.Adj u v → P u → P v) →
      ∀ u ∈ B, P u → ∀ v ∈ B, P v) : SimpleIsStronglyConnectedSet D B := by
  refine ⟨non, fun x hx y hy ↦ ?_⟩
  refine FenceTraversals.path_of_within (F := fun v ↦ v ∈ B) (G := D) ?_ hx
  refine joined (fun z ↦ FenceTraversals.Reach
    (FenceTraversals.within D (fun v ↦ v ∈ B)) x z) ?_ x hx .refl y hy
  exact fun _ hu _ hv edge h ↦ h.tail ⟨edge,hu,hv⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Spines
