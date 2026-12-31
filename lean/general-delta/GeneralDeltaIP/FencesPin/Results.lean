import GeneralDeltaChallenges.FencesSetup
import GeneralDeltaIP.WallGraphSector.Results

/-! # Adjoining a single apex to the top contacts of a grid -/

namespace GroupOptimization.GeneralDeltaIP.Fences

open Rooms WallGraph

theorem pin : Pin := by
  intro E V n G o P layout off top
  have sub (i : Grid.Vertex n) : P i.1.val i.2.val ⊆ area P n :=
    fun _ h ↦ ⟨i.1.val,i.2.val,Nat.zero_le _,Nat.le_of_lt_succ i.1.isLt,
      Nat.zero_le _,Nat.le_of_lt_succ i.2.isLt,h⟩
  have lift {A B : Set V} (h : touch G.a G.b (Torso.ordinary G o) A B) :
      touch G.a G.b G.graph A B := by
    obtain ⟨x,hx,y,hy,e,he,hit⟩ := h
    exact ⟨x,hx,y,hy,e,he.1,hit⟩
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rintro (_ | i)
    · exact Set.singleton_nonempty o
    exact layout.live i.1.val i.2.val (by omega) (by omega)
  · rintro (_ | i) (_ | j) v hi hj
    · rfl
    · exact (off (sub j hj) hi).elim
    · exact (off (sub i hi) hj).elim
    obtain ⟨x,y⟩ := layout.apart i.1.val i.2.val j.1.val j.2.val
      (by omega) (by omega) (by omega) (by omega) v hi hj
    exact congrArg some (Prod.ext (Fin.ext x) (Fin.ext y))
  · rintro (_ | i)
    · change Tied _ _ _ {o}
      rintro _ _ _ rfl _ rfl
      rfl
    exact (layout.tied i.1.val i.2.val (by omega) (by omega)).more Set.inter_subset_left
  · rintro (i | (⟨i,j⟩ | ⟨i,j⟩))
    · exact ⟨o,rfl,top i.val (by omega)⟩
    · exact lift (layout.across i.val j.val i.isLt (by omega))
    exact lift (layout.along i.val j.val (by omega) j.isLt)
  apply Set.iUnion_subset
  rintro (_ | i)
  · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  exact (sub i).trans (Set.subset_insert _ _)

end GroupOptimization.GeneralDeltaIP.Fences
