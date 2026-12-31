import GeneralDeltaChallenges.TableCluster
import GeneralDeltaIP.TableBest.Results

/-! # Assigning untouched mark clusters to the two sides of a cut -/

namespace GroupOptimization.GeneralDeltaIP.TableCluster

open TableCut Relations
open scoped Classical

variable {E W : Type} {P S T A B : Set E} {s : W → Set E} {L D : Set W} {i : W} {e : E}

private theorem cluster_eq (layout : Layout P s) {j : W} (hi : e ∈ s i) (hj : e ∈ s j) :
    i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (layout.apart i j ne) hi hj

private theorem group_mem (h : e ∈ group s L D i) : i ∈ L ∧ i ∉ D ∧ e ∈ s i := by
  unfold group at h
  split at h
  · rename_i good
    exact ⟨good.1,good.2,h⟩
  exact h.elim

private theorem right_mem (h : e ∈ right s L D) : ∃ i, i ∉ L ∧ i ∉ D ∧ e ∈ s i := by
  obtain ⟨i,hi,mem⟩ := Set.mem_iUnion₂.mp h
  exact ⟨i,fun yes ↦ hi (.inl yes),fun yes ↦ hi (.inr yes),mem⟩

/-- The two lists can each grow by one mark if the new clusters are
untouched and disjoint from one another. -/
private theorem add_marks [Fintype E] {X : Set W} (layout : Layout P s)
    (old : Allowed s L S T)
    (left : ∀ e ∈ A, ∃ i, i ∈ X ∧ i ∈ L ∧ i ∉ touched s S T ∧ e ∈ s i)
    (right : ∀ e ∈ B, ∃ i, i ∉ X ∧ i ∉ touched s S T ∧ e ∈ s i)
    (smallA : A.ncard ≤ 1) (smallB : B.ncard ≤ 1) : Allowed s L (S ∪ A) (T ∪ B) := by
  refine ⟨Set.union_subset old.1 ?_,Set.union_subset old.2.1 ?_,Set.disjoint_left.mpr ?_,?_⟩
  · intro e he
    obtain ⟨i,_,hi,_,mem⟩ := left e he
    exact Set.mem_iUnion₂.mpr ⟨i,hi,mem⟩
  · intro e he
    obtain ⟨i,_,_,mem⟩ := right e he
    exact Set.mem_iUnion.mpr ⟨i,mem⟩
  · rintro e (hs|ha) (ht|hb)
    · exact Set.disjoint_left.mp old.2.2.1 hs ht
    · obtain ⟨i,_,fresh,mem⟩ := right e hb
      exact fresh ⟨e,.inl hs,mem⟩
    · obtain ⟨i,_,_,fresh,mem⟩ := left e ha
      exact fresh ⟨e,.inr ht,mem⟩
    obtain ⟨i,hi,_,_,mem⟩ := left e ha
    obtain ⟨j,hj,_,mem'⟩ := right e hb
    exact hj (cluster_eq layout mem mem' ▸ hi)
  intro i
  have la (e) (ha : e ∈ A) (mem : e ∈ s i) : i ∈ X ∧ i ∉ touched s S T := by
    obtain ⟨j,hj,_,fresh,mem'⟩ := left e ha
    obtain rfl := cluster_eq layout mem mem'
    exact ⟨hj,fresh⟩
  have rb (e) (hb : e ∈ B) (mem : e ∈ s i) : i ∉ X ∧ i ∉ touched s S T := by
    obtain ⟨j,hj,fresh,mem'⟩ := right e hb
    obtain rfl := cluster_eq layout mem mem'
    exact ⟨hj,fresh⟩
  by_cases hit : i ∈ touched s S T
  · refine le_trans (Set.ncard_le_ncard ?_) (old.2.2.2 i)
    rintro e ⟨(hs|ha)|(ht|hb),mem⟩
    · exact ⟨.inl hs,mem⟩
    · exact ((la e ha mem).2 hit).elim
    · exact ⟨.inr ht,mem⟩
    exact ((rb e hb mem).2 hit).elim
  have fresh : (S ∪ A ∪ (T ∪ B)) ∩ s i ⊆ (A ∩ s i) ∪ (B ∩ s i) := by
    rintro e ⟨(hs|ha)|(ht|hb),mem⟩
    · exact (hit ⟨e,.inl hs,mem⟩).elim
    · exact .inl ⟨ha,mem⟩
    · exact (hit ⟨e,.inr ht,mem⟩).elim
    exact .inr ⟨hb,mem⟩
  by_cases side : i ∈ X
  · refine le_trans (Set.ncard_le_ncard (fresh.trans ?_)) smallA
    exact fun e he ↦ he.elim And.left fun h ↦ ((rb e h.1 h.2).1 side).elim
  refine le_trans (Set.ncard_le_ncard (fresh.trans ?_)) smallB
  exact fun e he ↦ he.elim (fun h ↦ (side (la e h.1 h.2).1).elim) And.left

theorem enlarge : Enlarge := by
  intro E W _ U P S T s L m span layout record D
  have old := record.1
  have marks : S ∪ T ⊆ ⋃ i, s i := by
    refine Set.union_subset ?_ old.2.1
    intro e he
    obtain ⟨i,_,mem⟩ := Set.mem_iUnion₂.mp (old.1 he)
    exact Set.mem_iUnion.mpr ⟨i,mem⟩
  have grouped (e) (h : e ∈ ⋃ i, group s L D i) : ∃ i, i ∈ L ∧ i ∉ D ∧ e ∈ s i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨i,group_mem hi⟩
  refine ⟨span,record.2.2.2.1.1,Set.disjoint_left.mpr ?_,layout.privateMarks.mono_right ?_,
    Set.disjoint_left.mpr ?_,?_,?_,?_⟩
  · rintro e he (ht|hr)
    · exact Set.disjoint_left.mp old.2.2.1 he ht
    obtain ⟨i,_,fresh,mem⟩ := right_mem hr
    exact fresh ⟨e,.inl he,mem⟩
  · rintro e ((h|hr)|hg)
    · exact marks h
    · obtain ⟨i,_,_,mem⟩ := right_mem hr
      exact Set.mem_iUnion.mpr ⟨i,mem⟩
    obtain ⟨i,_,_,mem⟩ := grouped e hg
    exact Set.mem_iUnion.mpr ⟨i,mem⟩
  · intro e hg other
    obtain ⟨i,hi,fresh,mem⟩ := grouped e hg
    rcases other with h|hr
    · exact fresh ⟨e,h,mem⟩
    obtain ⟨j,hj,_,mem'⟩ := right_mem hr
    exact hj (cluster_eq layout mem mem' ▸ hi)
  · intro i j ne
    exact (layout.apart i j ne).mono (fun _ h ↦ (group_mem h).2.2)
      (fun _ h ↦ (group_mem h).2.2)
  · apply fullAssignment U P S T _ _ _ m span record
    intro A ha sa B hb sb
    refine add_marks (X := ∅) layout old (fun _ h ↦ (ha h).elim) ?_ sa sb
    intro e he
    rcases hb he with hr|hg
    · obtain ⟨i,_,fresh,mem⟩ := right_mem hr
      exact ⟨i,Set.notMem_empty _,fresh,mem⟩
    obtain ⟨i,_,fresh,mem⟩ := grouped e hg
    exact ⟨i,Set.notMem_empty _,fresh,mem⟩
  intro i
  apply fullAssignment U P S T _ _ _ m span record
  intro A ha sa B hb sb
  refine add_marks (X := {i} ∩ L) layout old
    (fun _ h ↦ ⟨i,⟨rfl,(group_mem (ha h)).1⟩,group_mem (ha h)⟩) ?_ sa sb
  intro e he
  rcases hb he with hr|hg
  · obtain ⟨j,hj,fresh,mem⟩ := right_mem hr
    exact ⟨j,fun hit ↦ hj hit.2,fresh,mem⟩
  obtain ⟨j,ne,hj⟩ := Set.mem_iUnion₂.mp hg
  exact ⟨j,fun hit ↦ ne hit.1,(group_mem hj).2⟩

end GroupOptimization.GeneralDeltaIP.TableCluster
