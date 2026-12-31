import GeneralDeltaChallenges.WallGraphArrest
import GeneralDeltaIP.WallGraphSector.Results

/-! # Turning disjoint escapes into chords through the exterior -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Function Tracks

private theorem select_ends {V I : Type} [Fintype V] {n : ℕ} (y : I → V)
    (P : Fin n → Set V) (dis : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (count : ∀ i, 2 ≤ (P i ∩ Set.range y).ncard) :
    ∃ f : Fin n × Bool → I, Injective f ∧ ∀ i, y (f i) ∈ P i.1 := by
  have two (i : Fin n) : ∃ u v, y u ∈ P i ∧ y v ∈ P i ∧ u ≠ v := by
    by_contra! bad
    have one : (P i ∩ Set.range y).Subsingleton := by
      rintro _ ⟨hu,u,rfl⟩ _ ⟨hv,v,rfl⟩
      exact congrArg y (bad u v hu hv)
    exact (by decide : ¬ 2 ≤ 1) ((count i).trans (Set.ncard_le_one_iff_subsingleton.mpr one))
  choose u v left right ne using two
  let f : Fin n × Bool → I := fun i ↦ if i.2 then v i.1 else u i.1
  have mem (i) : y (f i) ∈ P i.1 := by
    unfold f
    split
    · exact right _
    exact left _
  refine ⟨f,?_,mem⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have same : i = j := by
    by_contra diff
    exact Set.disjoint_left.mp (dis diff) (mem (i,b)) (eq.symm ▸ mem (j,c))
  subst j
  cases b <;> cases c <;> simp [f,ne i,(ne i).symm] at eq ⊢

theorem escapeSpans_of_match (pair : MatchMarks) : EscapeSpans := by
  rintro M V I _ _ a b X h W B A T Y d n r blocks _ away dis deg connected size
    ⟨u,y,R,arms,separate⟩
  have inj : Injective y := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (separate ne) (arms i).last (eq.symm ▸ (arms j).last)
  have many : quota d n ≤ (Set.range y).ncard := by
    rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨P,apart,conn⟩ := pair a b Y T (Set.range y) d n deg connected
    (Set.range_subset_iff.mpr fun i ↦ (arms i).target) many
  obtain ⟨f,mono,ends⟩ := select_ends y P apart (fun j ↦ (conn j).2.2)
  choose z src using fun i ↦ blocks.1 i (arms i).source
  let S := fun i ↦ P i ∪ R (f (i,false)) ∪ R (f (i,true))
  have mark (i) : W.nodes (z i) ∈ B i := by rw [src]; exact (arms i).source
  have single (i) (w) (hw : W.nodes w ∈ R i) : w = z i := by
    have off := Set.disjoint_left.mp away (Set.mem_range_self w)
    rcases (arms i).uses hw with eq|eq|hit
    · exact W.vertices (eq.trans (src i).symm)
    · exact (off (.inr (eq.symm ▸ (arms i).target))).elim
    exact (off (.inl hit)).elim
  refine ⟨z ∘ f,S,⟨fun i ↦ blocks.2.1 _ _ (mark (f i)),?_⟩,?_,?_⟩
  · intro i j near
    exact mono (blocks.2.2 _ _ _ _ (mark (f i)) (mark (f j)) near)
  · intro i
    have first := ((conn i).2.1.more (Set.subset_univ _)).merge (arms (f (i,false))).tied
      ⟨_,ends (i,false),(arms _).last⟩
    have both := first.merge (arms (f (i,true))).tied
      ⟨_,.inl (ends (i,true)),(arms _).last⟩
    refine ⟨.inl (.inr ?_),.inr ?_,both,?_⟩
    · rw [comp_apply,src]
      exact (arms _).first
    · rw [comp_apply,src]
      exact (arms _).first
    rintro w ((inside|left)|right)
    · exact (Set.disjoint_left.mp away (Set.mem_range_self w) (.inr ((conn i).1 inside))).elim
    · exact .inl (single _ _ left)
    exact .inr (single _ _ right)
  have unique (i j : Fin n) (ne : i ≠ j) (c : Bool) :
      Disjoint (P i) (R (f (j,c))) := by
    apply Set.disjoint_left.mpr
    intro v hv hit
    have target := (conn i).1 hv
    rcases (arms _).uses hit with eq|eq|mem
    · exact Set.disjoint_left.mp away ⟨_,(src _).trans eq.symm⟩ (.inr target)
    · exact Set.disjoint_left.mp (apart ne) hv (eq.symm ▸ ends (j,c))
    exact Set.disjoint_left.mp dis mem target
  intro i j ne
  have distinct (c e : Bool) : Disjoint (R (f (i,c))) (R (f (j,e))) :=
    separate (fun eq ↦ ne (congrArg Prod.fst (mono eq)))
  have arm (c : Bool) : Disjoint (R (f (i,c))) (S j) := by
    simp only [S,Set.disjoint_union_right]
    exact ⟨⟨(unique j i ne.symm c).symm,distinct c false⟩,distinct c true⟩
  have block : Disjoint (P i) (S j) := by
    simp only [S,Set.disjoint_union_right]
    exact ⟨⟨apart ne,unique i j ne false⟩,unique i j ne true⟩
  simp only [S,Set.disjoint_union_left]
  exact ⟨⟨block,arm false⟩,arm true⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
