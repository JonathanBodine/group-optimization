import GeneralDeltaIP.RankError.Matrix
import GeneralDeltaIP.Regularity.Distance

/-! # Graph distance is the rank of the difference

Two identity charts agree exactly on the left kernel of the difference.
Rank–nullity gives the distance formula and one half of 50ebfa2a14f2a9af.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Matrix Module Binary

variable {r s : ℕ} (A B : Matrix (Fin r) (Fin s) (ZMod 2))

theorem inf_graph :
    graph A ⊓ graph B = (LinearMap.ker (A - B)ᵀ.mulVecLin).map (graphMap A) := by
  ext z
  rw [Submodule.mem_inf,Submodule.mem_map]
  constructor
  · rintro ⟨ha,hb⟩
    rw [← range_graphMap,LinearMap.mem_range] at ha
    obtain ⟨x,rfl⟩ := ha
    refine ⟨x,?_,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose,vecMul_sub,sub_eq_zero]
    rw [mem_graph,graphMap_apply] at hb
    exact hb
  · rintro ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose,vecMul_sub,sub_eq_zero] at hx
    rw [mem_graph,mem_graph,graphMap_apply]
    exact ⟨rfl,hx⟩

theorem distance_graph : distance (graph A) (graph B) = (A - B).rank := by
  rw [distance,finrank_graph,finrank_graph,max_self,inf_graph,
    ← (Submodule.equivMapOfInjective _ (graphMap_injective A) _).finrank_eq]
  have h := (A - B)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [range_mulVecLin,col_transpose,← rank_eq_finrank_span_row,finrank_pi,Fintype.card_fin] at h
  omega

theorem distance_error (T : Matrix (Fin r) (Fin s) ℤ) :
    distance (graph A) (graph (T.map (Int.castRingHom (ZMod 2)))) = error A T :=
  distance_graph A _

theorem regularDistance_le_mu : regularDistance (graph A) ≤ mu A := by
  obtain ⟨T,hT,hmin⟩ := exists_min_error A
  exact ((regular_graph hT).bound _).trans_eq ((distance_error A T).trans hmin)

end GroupOptimization.GeneralDeltaIP.RankError
