import GeneralDeltaChallenges.SectorsSplit
import GeneralDeltaIP.CarveAttach.Results

/-! # Two disjoint pairs of opposite contacts cannot both lie on one side -/

namespace GroupOptimization.GeneralDeltaIP.Sectors

open Relations WallGraph Carve Rooms
open scoped Classical

theorem trim : Trim := by
  rintro E V F m n a b H c d q z e t u A S loop color reg tied rim ⟨r,hr,hz⟩ w flat
  obtain ⟨near,ends,_⟩ := attach loop color reg
  let f : Bits V := fun x ↦ if x ∈ A then w x else w r
  have agrees (x) (hx : x ∈ S ∩ closed z A) : f x = w x := by
    by_cases ha : x ∈ A
    · exact ite_eq_left ha
    refine (ite_eq_right ha).trans (rim w ?_ _ ⟨hr,hz⟩ _ ⟨hx.1,hx.2.resolve_left ha⟩)
    rintro i hi j hj ⟨l,hl,edge⟩
    exact flat _ ⟨hi.1,Or.inr hi.2⟩ _ ⟨hj.1,Or.inr hj.2⟩ ⟨l,Or.inr hl,edge⟩
  have step (i) (hi : i ∈ H) (l : a i ∈ S) (r : b i ∈ S) : f (a i) = f (b i) := by
    by_cases touch : a i ∈ A ∨ b i ∈ A
    · have hit := near (show i ∈ fringe a b H A from ⟨hi,touch⟩)
      have left : a i ∈ S ∩ closed z A := ⟨l,(ends hit).2.1⟩
      have right : b i ∈ S ∩ closed z A := ⟨r,(ends hit).2.2⟩
      rw [agrees _ left,agrees _ right]
      exact flat _ left _ right ⟨i,Or.inl hit,Or.inl ⟨rfl,rfl⟩⟩
    rw [not_or] at touch
    exact (ite_eq_right touch.1).trans (ite_eq_right touch.2).symm
  intro x hx y hy
  rw [← agrees _ hx,← agrees _ hy]
  apply tied f _ _ hx.1 _ hy.1
  rintro _ h _ g ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact step i hi h g
  exact (step i hi g h).symm

private theorem linked {E V : Type} {a b : E → V} {H : Set E} {S T : Set V}
    (s : Tied a b H S) (t : Tied a b H T) (edge : touch a b H S T) :
    Tied a b H (S ∪ T) := by
  obtain ⟨x,hx,y,hy,hit⟩ := edge
  have tied := (s.adjoin hx hit).merge t ⟨y,Set.mem_insert _ _,hy⟩
  rwa [Set.insert_union,Set.insert_eq_of_mem (Set.mem_union_right S hy)] at tied

theorem same : Same := by
  intro E V F m n a b H c d q z e t A Q I O u col reg disk frame circ opp si so
  obtain ⟨j,mono,atQ⟩ := circ.order
  let D (B : Set V) (i : Fin 4) := (B ∪ Q i) ∩ closed z A
  have atD (B) (i) : z (j i) ∈ D B i :=
    ⟨Or.inr (atQ i),Or.inr (Set.mem_range_self _)⟩
  have part (B : Set V) (sub : B ⊆ A) (bt : Tied a b H B) (i)
      (edge : touch a b H B (Q i)) : Tied a b (half c d H t e u) (D B i) := by
    apply trim circ.loop col reg (linked bt (frame.tied i) edge)
    · have eq : (B ∪ Q i) ∩ Set.range z = Q i ∩ Set.range z := by
        rw [Set.union_inter_distrib_right,(reg.dis.mono_left sub).inter_eq,Set.empty_union]
      rw [eq]
      exact circ.path i
    exact ⟨z (j i),Or.inr (atQ i),Set.mem_range_self _⟩
  have pair (B : Set V) (sub : B ⊆ A) (bt : Tied a b H B) (i k)
      (edge : touch a b H B (Q i)) (edge' : touch a b H B (Q k)) :
      Tied a b (half c d H t e u) (D B i ∪ D B k) := by
    apply (part B sub bt i edge).merge (part B sub bt k edge')
    obtain ⟨x,hx,_⟩ := edge
    exact ⟨x,⟨Or.inl hx,Or.inl (sub hx)⟩,Or.inl hx,Or.inl (sub hx)⟩
  have sep (i k : Fin 4) (ne : i ≠ k) : Disjoint (D I i) (D O k) := by
    apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
    exact ⟨⟨opp.apart,opp.outI.mono_right (Set.subset_iUnion Q k)⟩,
      (opp.outO.mono_right (Set.subset_iUnion Q i)).symm,frame.sep ne⟩
  have dis : Disjoint (D I 0 ∪ D I 2) (D O 1 ∪ D O 3) := by
    simp only [Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨sep _ _ (by decide),sep _ _ (by decide)⟩,sep _ _ (by decide),sep _ _ (by decide)⟩
  exact disk.avoid _ _ (pair I si opp.inner 0 2 opp.north opp.south)
    (pair O so opp.outer 1 3 opp.east opp.west) dis (j 0) (j 1) (j 2) (j 3)
    (mono (by decide)) (mono (by decide)) (mono (by decide))
    (Or.inl (atD I 0)) (Or.inl (atD O 1)) (Or.inr (atD I 2)) (Or.inr (atD O 3))

end GroupOptimization.GeneralDeltaIP.Sectors
