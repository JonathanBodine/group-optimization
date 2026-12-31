import GeneralDeltaChallenges.MarkHub
import GeneralDeltaIP.MarkInside.Results

/-! # Selecting arms with a common boundary contact

Each piece has three distinct endpoints and at least two exits. Record
the remaining boundary vertex, if any, and select a common value. Arms
from different pieces can meet only there.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset
open scoped Classical

namespace HubSelection

variable {ι V : Type} {G : Ends ι V} {Y L : Set ι} {r : Fin 3 → ι}
    {a y : Fin 3 → V} {P : Fin 3 → Set V}

def contact {D : Set V} : Option ↥D → Set V
  | none => ∅
  | some u => {u.val}

theorem valid {D : Set V} (t : Option ↥D) : (contact t).Subsingleton ∧ contact t ⊆ D := by
  cases t with
  | none => exact ⟨Set.subsingleton_empty,Set.empty_subset _⟩
  | some u => exact ⟨Set.subsingleton_singleton,Set.singleton_subset_iff.mpr u.property⟩

theorem record [Fintype V] (pieces : Pieces G Y L r a y P) (two : 2 ≤ (exits G Y L).ncard) :
    ∃ t : Option ↥(border G Y), Set.range y = exits G Y L ∪ contact t := by
  let W := Set.range y \ exits G Y L
  have old : W ⊆ border G Y := by
    rintro _ ⟨⟨i,rfl⟩,off⟩
    exact (pieces.ends i).resolve_left off
  have small : W.Subsingleton := by
    have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range y) (exits G Y L)
    rw [Set.inter_eq_right.mpr pieces.all,Set.ncard_range_of_injective pieces.inj,
      Nat.card_fin] at eq
    apply Set.ncard_le_one_iff_subsingleton.mp
    unfold W
    omega
  have repr : ∃ t : Option ↥(border G Y), W = contact t := by
    rcases W.eq_empty_or_nonempty with empty | ⟨u,hu⟩
    · exact ⟨none,empty⟩
    exact ⟨some ⟨u,old hu⟩,small.eq_singleton_of_mem hu⟩
  obtain ⟨t,eq⟩ := repr
  exact ⟨t,by rw [← eq]; exact (Set.union_sdiff_cancel pieces.all).symm⟩

end HubSelection

open HubSelection

theorem chooseHub : ChooseHub := by
  intro ι C V _ _ _ G cog e a s d Y F T L hs large net pool ex sub
  have choices (c : C) : ∃ (y : Fin 3 → V) (P : Fin 3 → Set V) (t : Option ↥(border G Y)),
      c ∈ T → Pieces G Y (L c) (e c) (a c) y P ∧
        Set.range y = exits G Y (L c) ∪ contact t := by
    by_cases hc : c ∈ T
    · obtain ⟨y,P,pieces⟩ := innerArms G cog e a s d Y F T L c hs large net pool ex sub hc
      have two : 2 ≤ (exits G Y (L c)).ncard := by rw [ex.count c hc]; have := pool.degree; omega
      obtain ⟨t,eq⟩ := record pieces two
      exact ⟨y,P,t,fun _ ↦ ⟨pieces,eq⟩⟩
    exact ⟨a c,fun _ ↦ ∅,none,fun h ↦ (hc h).elim⟩
  choose y P color ok using choices
  obtain ⟨t,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (t := univ) (f := color) (n := s) (fun _ _ ↦ mem_univ _) univ_nonempty (by
      rw [card_univ,Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm]
      exact ex.many)
  obtain ⟨A,chosen,size⟩ := exists_subset_card_eq many
  have inT : A ⊆ T := chosen.trans (filter_subset _ _)
  have arms (c) (hc : c ∈ A) := (ok c (inT hc)).1
  have ends (c) (hc : c ∈ A) : Set.range (y c) = exits G Y (L c) ∪ contact t := by
    rw [(ok c (inT hc)).2,(mem_filter.mp (chosen hc)).2]
  refine ⟨A,inT,size,contact t,y,P,(valid t).1,(valid t).2,arms,ends,?_⟩
  rintro c hc b hb i j ne v ⟨vi,vj⟩
  by_cases same : c = b
  · subst b
    have ij : i ≠ j := fun h ↦ ne (by rw [h])
    exact (Set.disjoint_left.mp ((arms c hc).disjoint i j ij) vi vj).elim
  have old := ex.apart c (inT hc) b (inT hb) same
    ⟨(arms c hc).inside i vi,(arms b hb).inside j vj⟩
  have mem : v ∈ Set.range (y c) := ⟨i,((arms c hc).stop i v vi (.inr old)).symm⟩
  rw [ends c hc] at mem
  exact mem.resolve_left fun h ↦ h.2 old

end GroupOptimization.GeneralDeltaIP.Mark
