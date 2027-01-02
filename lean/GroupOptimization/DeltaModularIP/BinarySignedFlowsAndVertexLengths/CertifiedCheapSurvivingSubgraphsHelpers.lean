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

variable {V E G : Type} [AddCommGroup G] {Γ : GainMultidigraph V E G}

theorem certifiedCheapSurvivingSubgraphs_aux_lift {x y : V} {l : List E}
    (h : Follows Γ x l y) (z : G) :
    ∃ q, Follows (cover Γ) (x,z) q (y,z+(l.map Γ.gain).sum) ∧ q.map Prod.fst = l := by
  induction l generalizing x z with
  | nil => exact ⟨[],by simp [Follows,show x = y from h],rfl⟩
  | cons i l ih =>
    obtain ⟨q,hq,eq⟩ := ih h.2 (z+Γ.gain i)
    refine ⟨(i,z)::q,⟨Prod.ext h.1 rfl,?_⟩,by simp [eq]⟩
    simpa only [cover,List.map_cons,List.sum_cons,add_assoc] using hq

theorem certifiedCheapSurvivingSubgraphs_aux_proj {x y : V × G} {l : List (E × G)}
    (h : Follows (cover Γ) x l y) :
    Follows Γ x.1 (l.map Prod.fst) y.1 ∧ y.2 = x.2 + ((l.map Prod.fst).map Γ.gain).sum := by
  induction l generalizing x with
  | nil => obtain rfl : x = y := h; simp [Follows]
  | cons i l ih =>
    obtain ⟨hq,eq⟩ := ih h.2
    refine ⟨⟨congrArg Prod.fst h.1,hq⟩,?_⟩
    have hi : i.2 = x.2 := congrArg Prod.snd h.1
    simpa [cover,hi,add_assoc] using eq

end
end GroupOptimization.DeltaModularIP
end
