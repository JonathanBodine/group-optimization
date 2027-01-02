import Challenges.DeltaModularIP.Shared.WorkingSquares
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

lemma GridPathFacts.outSide {Q U V : Set Sphere} (hu : Side Q U) (hv : Side Q V)
    (ne : U ≠ V) : V ⊆ (closure U)ᶜ := by
  rintro z hz hc
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, _, rfl⟩ := hv
  have pre : IsPreconnected (insert z (connectedComponentIn Qᶜ x)) :=
    isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset hc subset_closure)
  have h := pre.subset_connectedComponentIn
    (Set.mem_insert_of_mem z (mem_connectedComponentIn hx))
    (Set.insert_subset (connectedComponentIn_subset _ _ hz) (connectedComponentIn_subset _ _))
  exact ne ((connectedComponentIn_eq (h (Set.mem_insert _ _))).trans
    (connectedComponentIn_eq hz).symm)

section

variable {R : RuralCompass α β ι} {t : ℤ} {M : GridModel R t} {D : Drawing R.nodeGraph}

lemma GridPathFacts.sub (M : GridModel R t) (S) : M.Q S ≤ R.nodeGraph := by
  refine le_trans (Graph.induce_le ?_) Graph.restrict_le
  rintro x ⟨e, _, he⟩
  exact he.vertex_mem

end
end GroupOptimization.DeltaModularIP
end
