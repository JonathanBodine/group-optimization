import GeneralDeltaChallenges.MatesBlocks

/-! # Ordering matching labels by section and primary status -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Signal

theorem sections_of_index (coords : Coordinates) : Sections := by
  rintro n M ⟨a,c⟩ ⟨b,d⟩
  constructor
  · have h : earlier M (a,c) ⊆ breaks M := fun _ he ↦ he.1
    have := Set.ncard_le_ncard h
    unfold sectionNo
    split <;> omega
  intro le
  have sub : earlier M (a,c) ⊆ earlier M (b,d) :=
    fun _ he ↦ ⟨he.1,he.2.trans_le le⟩
  have count := Set.ncard_le_ncard sub
  have side : (if c then 1 else 0 : ℕ) ≤ (if d then 1 else 0 : ℕ) := by
    cases c <;> cases d <;> simp [index] at le ⊢
    omega
  refine ⟨Nat.add_le_add count side, ?_⟩
  intro eq
  simp only [sectionNo] at eq
  have cd : c = d := by
    cases c <;> cases d <;> simp at eq side ⊢
    omega
  subst d
  have same := Set.eq_of_subset_of_ncard_le sub (by omega)
  have cmp := (coords (n := n)).2.2.1
  refine ⟨rfl, le_of_not_gt (fun h ↦ le.not_gt ((cmp b a c).mpr h)), ?_⟩
  intro i lo hi
  by_contra bad
  have mem : (i,c) ∈ earlier M (b,c) :=
    ⟨bad,(cmp _ _ c).mpr (Fin.castSucc_lt_succ.trans_le hi)⟩
  rw [← same] at mem
  exact lo.not_gt ((cmp i.castSucc a c).mp mem.2)

theorem pieces_of_sections (sec : Sections) (follow : Follows) : Pieces := by
  intro n k M small
  let key (u : Label n) : Fin (2 * (k+2)) :=
    ⟨piece M u, by
      have := (sec M u u).1
      unfold piece
      split <;> omega⟩
  have parts (u v : Label n) (eq : key u = key v) :
      sectionNo M u = sectionNo M v ∧ (primary M u ↔ primary M v) := by
    have h : piece M u = piece M v := congrArg Fin.val eq
    by_cases hu : primary M u <;> by_cases hv : primary M v <;>
      simp [piece,hu,hv] at h ⊢ <;> omega
  have travel (u v : Label n) (eq : key u = key v) (le : index u ≤ index v) :
      follows M u v := ((sec M u v).2 le).2 (parts u v eq).1
  have chooseSign (i : Fin (2 * (k+2))) : ∃ s : Bool, ∀ u v, key u = i → key v = i →
      index u < index v → s = heading M u := by
    let members := {u | key u = i}
    by_cases ne : members.Nonempty
    · obtain ⟨w,hw,least⟩ := Set.exists_min_image members index members.toFinite ne
      refine ⟨heading M w, ?_⟩
      intro u v hu hv lt
      have left := travel w u (Eq.trans hw hu.symm) (least u hu)
      have right := travel u v (hu.trans hv.symm) lt.le
      exact ((follow M w u left).2.2 v right lt).symm
    exact ⟨false, fun u _ hu _ _ ↦ (ne ⟨u,hu⟩).elim⟩
  choose sign hsign using chooseSign
  refine ⟨⟨key,sign,?_,?_,?_⟩, fun _ ↦ rfl⟩
  · intro u v lt
    change piece M u ≤ piece M v
    obtain ⟨le, step⟩ := (sec M u v).2 lt.le
    unfold piece
    rcases le.eq_or_lt with eq | less
    · rw [eq]
      by_cases hv : primary M v
      · rw [ite_eq_left hv, ite_eq_left ((follow M _ _ (step eq)).1 hv)]
      rw [ite_eq_right hv]
      split <;> omega
    split <;> split <;> omega
  · intro u v eq
    refine ⟨?_, (parts u v eq).2⟩
    rcases le_total (index u) (index v) with le | le
    · exact (travel u v eq le).1
    exact (travel v u eq.symm le).1.symm
  · intro u v eq lt
    rw [hsign _ u v rfl eq.symm lt]
    exact (follow M u v (travel u v eq lt.le)).2.1 lt

end GroupOptimization.GeneralDeltaIP.Mates
