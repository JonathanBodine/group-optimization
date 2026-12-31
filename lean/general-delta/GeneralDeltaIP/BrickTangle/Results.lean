import GeneralDeltaChallenges.BrickArray

/-! # Counting paths touching sparse shores and orienting the cuts -/

namespace GroupOptimization.GeneralDeltaIP.Brick

private theorem bounded_hits {E I J : Type} [Fintype I] [Fintype J]
    {p : I → Set E} {b : J → Set E} {d : ℕ} (paths : Paths p b d) (S : Set J) :
    (⋃ j ∈ S, hit p (b j)).ncard ≤ S.ncard * d := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => simp
  | @insert j S hj _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hj,Nat.succ_mul,add_comm (S.ncard * d)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (paths.length j) ih)

theorem fewHits : FewHits := by
  intro E I _ m n d p b paths S k sparse
  obtain ⟨A,B,ha,hb,loc⟩ := sparse
  have cover : hit p S ⊆ ⋃ j ∈ A ×ˢ B, hit p (b j) := by
    rintro i ⟨x,hx,inS⟩
    obtain ⟨⟨r,c⟩,sub⟩ := paths.cover i
    have pos : (r,c) ∈ A ×ˢ B := loc r c fun h ↦ h (sub hx) inS
    exact Set.mem_biUnion pos ⟨x,hx,sub hx⟩
  refine (Set.ncard_le_ncard cover).trans ((bounded_hits paths _).trans ?_)
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul ha hb)

theorem tangle : Tangle := by
  intro E I _ _ U w L p live sep pos many orient
  have avoid (X Y Z : Set E) (hx : Small p L X) (hy : Small p L Y) (hz : Small p L Z) :
      X ∪ Y ∪ Z ≠ Set.univ := by
    intro cover
    have sub : Set.univ ⊆ hit p X ∪ hit p Y ∪ hit p Z := by
      intro i _
      obtain ⟨x,hx⟩ := live i
      have mem : x ∈ X ∪ Y ∪ Z := cover.symm ▸ Set.mem_univ x
      rcases mem with (h|h)|h
      · exact .inl (.inl ⟨x,hx,h⟩)
      · exact .inl (.inr ⟨x,hx,h⟩)
      exact .inr ⟨x,hx,h⟩
    have bound := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add hx hy)) hz))
    rw [Set.ncard_univ] at bound
    omega
  refine ⟨?_,fun X Y Z _ _ _ ↦ avoid X Y Z,?_⟩
  · intro S order
    constructor
    · intro small other
      exact avoid S S Sᶜ small small other (by simp)
    intro other
    exact (orient S order).resolve_right other
  intro x
  apply (Set.ncard_le_one_iff_subsingleton.mpr ?_).trans pos
  rintro i ⟨_,hi,rfl⟩ j ⟨_,hj,rfl⟩
  by_contra ne
  exact Set.disjoint_left.mp (sep ne) hi hj

end GroupOptimization.GeneralDeltaIP.Brick
