import GeneralDeltaIP.FlowTrail.Route
import GroupOptimization.EP.GainGraph
import GeneralDeltaIP.FlowEquality.Words

/-! # Extracting a simple cycle without repeating a physical edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph
open private Equality.telescope from GeneralDeltaIP.FlowEquality.Words

theorem subcycle {D : GainMultidigraph V I G} {u : V} (L : List I)
    (w : Follows D u L u) (ne : L ≠ []) :
    ∃ C : SimpleCycle D, C.arcs.Sublist L := by
  by_cases nd : (L.map D.tail).Nodup
  · exact ⟨⟨⟨_,_,_,w⟩,rfl,ne,nd⟩,List.Sublist.refl _⟩
  obtain ⟨p,e,m,j,s,rfl,h⟩ := GainGraphs.duplicate_tails L nd
  obtain ⟨v,_,a,b⟩ := (follows_append _ _).mp w
  obtain ⟨z,c,d⟩ := (follows_append _ _).mp b
  have e' : D.tail j = z ∧ Follows D (D.head j) s u := d
  have eq : v = z := a.symm.trans (h.trans e'.1)
  subst z
  obtain ⟨C,sub⟩ := subcycle (D := D) (u := v) (e::m) ⟨a,c⟩ (by simp)
  refine ⟨C,sub.trans ?_⟩
  exact (List.Sublist.cons_cons _ (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
termination_by L.length
decreasing_by subst_vars; simp; omega

theorem simplePart : SimplePart := by
  intro V I G f γ S h eq
  obtain ⟨e,a⟩ := h
  have rest : ∑ i ∈ S.erase e, Values f i = atom (f e).head - atom (f e).tail := by
    rw [← add_sum_erase _ _ a] at eq
    rw [eq_neg_of_add_eq_zero_right eq,Values,Dart.val,neg_sub]
  obtain ⟨L,w,nd,sub⟩ := route f γ _ _ _ rest
  have W : Follows (gainLift f γ) (f e).tail ((e,true)::L) (f e).tail := ⟨rfl,w⟩
  obtain ⟨C,hs⟩ := subcycle _ W (by simp)
  have hnd : (C.arcs.map Prod.fst).Nodup := by
    apply List.Nodup.sublist (hs.map Prod.fst)
    refine List.nodup_cons.mpr ⟨?_,nd⟩
    intro bad
    obtain ⟨i,hi,h⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub i hi)).1 h
  refine ⟨C,hnd,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rcases List.mem_cons.mp (hs.subset hj) with rfl|z
    · exact a
    exact (mem_erase.mp (sub j z)).2
  rw [List.sum_toFinset _ hnd,Equality.telescope C.follows,C.closed,sub_self]

end GroupOptimization.GeneralDeltaIP.Flow.Trail
