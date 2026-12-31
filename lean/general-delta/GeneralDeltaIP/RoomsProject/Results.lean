import GeneralDeltaChallenges.RoomsPaired
import GeneralDeltaIP.Torso.Results

/-! # Projecting a layout to retained vertices -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

open WallGraph

private theorem union_tied {E V : Type} {a b : E → V} {H : Set E} {S T : Set V}
    (s : Tied a b H S) (t : Tied a b H T) (edge : touch a b H S T) :
    Tied a b H (S ∪ T) := by
  obtain ⟨x,hx,y,hy,hit⟩ := edge
  have tied := (s.adjoin hx hit).merge t ⟨y,Set.mem_insert _ _,hy⟩
  rwa [Set.insert_union,Set.insert_eq_of_mem (Set.mem_union_right S hy)] at tied

theorem project_of : Both → Project := by
  intro both E V n a b H P layout A Z inside live
  have sub (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : P i j ⊆ A :=
    fun _ h ↦ inside ⟨i,j,Nat.zero_le _,hi,Nat.zero_le _,hj,h⟩
  have link (i j s t : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hs : s ≤ n) (ht : t ≤ n)
      (diff : i ≠ s ∨ j ≠ t) (edge : touch a b H (P i j) (P s t)) :
      touch Prod.fst Prod.snd (Torso.roads a b H A Z) (view P Z i j) (view P Z s t) := by
    apply both (live i j hi hj) (live s t hs ht)
    · apply Set.disjoint_left.mpr
      intro w h g
      obtain ⟨u,v⟩ := layout.apart i j s t hi hj hs ht w h.1 g.1
      exact diff.elim (fun ne ↦ ne u) (fun ne ↦ ne v)
    have tied := union_tied (layout.tied i j hi hj) (layout.tied s t hs ht) edge
    have result := Torso.trace a b H A Z _ (Set.union_subset (sub i j hi hj) (sub s t hs ht)) tied
    rwa [Set.union_inter_distrib_right] at result
  refine ⟨live,?_,?_,?_,?_⟩
  · exact fun i j hi hj ↦ Torso.trace a b H A Z _ (sub i j hi hj) (layout.tied i j hi hj)
  · exact fun i j s t hi hj hs ht w h g ↦ layout.apart i j s t hi hj hs ht w h.1 g.1
  · intro i j hi hj
    exact link i j (i+1) j hi.le hj hi hj (Or.inl (by omega)) (layout.across i j hi hj)
  intro i j hi hj
  exact link i j i (j+1) hi hj.le hi hj (Or.inr (by omega)) (layout.along i j hi hj)

end GroupOptimization.GeneralDeltaIP.Rooms
