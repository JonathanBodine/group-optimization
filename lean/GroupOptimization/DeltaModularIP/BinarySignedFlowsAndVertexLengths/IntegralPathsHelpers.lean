import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow
open VertexLengths

section

open disjointPathsForBatch_aux_Routing disjointPathsForBatch_aux_Routing.Port
open GroupConstrainedIP.disjointPathsForBatch_aux_LP.Network
open private disjointPathsForBatch_aux_visits_mem disjointPathsForBatch_aux_filled
  disjointPathsForBatch_aux_filled_cost disjointPathsForBatch_aux_cap_le
  disjointPathsForBatch_aux_assigned disjointPathsForBatch_aux_feasible
  disjointPathsForBatch_aux_integral Assignment.disjointPathsForBatch_aux_paths
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm

open Polyhedra

theorem integralPaths_aux_follows {V E V' E' : Type}
    {Γ : GainMultidigraph V E Unit} {D : GainMultidigraph V' E' Unit}
    (v : V → V') (e : E → E') (ht : ∀ i, D.tail (e i) = v (Γ.tail i))
    (hh : ∀ i, D.head (e i) = v (Γ.head i)) {x y : V} {l : List E}
    (h : Follows Γ x l y) : Follows D (v x) (l.map e) (v y) := by
  induction l generalizing x with
  | nil => exact congrArg v (show x = y from h)
  | cons i l ih =>
    simp only [Follows] at h
    simp only [List.map_cons,Follows,ht,hh,h.1,ih h.2,and_self]

end
end GroupOptimization.DeltaModularIP
end
