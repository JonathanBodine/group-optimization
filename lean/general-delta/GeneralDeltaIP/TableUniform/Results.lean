import GeneralDeltaChallenges.TableMerge

/-! # Reconciling denied entries within a fixed error class

A conflict on a column forces every row to match one of two tags
there. Splitting on that match makes at least one varying test constant
in each of the two parts.
-/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Relations
open scoped Classical

variable {E I C J : Type} (p : I → E) (tag : J → E → C)

private def varying (X : Set I) :=
  {j | ∃ i ∈ X, ∃ l ∈ X, tag j (p i) ≠ tag j (p l)}

private theorem drop [Fintype J] {X Y : Set I} {j : J} {e : E}
    (sub : Y ⊆ X) (live : j ∈ varying p tag X) (fixed : ∀ i ∈ Y, tag j (p i) = tag j e) :
    (varying p tag Y).ncard < (varying p tag X).ncard := by
  refine Set.ncard_lt_ncard ?_
  constructor
  · rintro k ⟨i,hi,l,hl,ne⟩
    exact ⟨i,sub hi,l,sub hl,ne⟩
  intro h
  obtain ⟨i,hi,l,hl,ne⟩ := h live
  exact ne ((fixed i hi).trans (fixed l hl).symm)

private theorem reconcile [Fintype I] [Fintype J] (onCols : J → Set E)
    (rows : I → Bits E) (err : J → Bits E) (n : ℕ) (X : Set I)
    (size : (varying p tag X).ncard ≤ n)
    (consistent : ∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → rows i e = err j e) :
    ∃ c : I → Bits E, (c '' X).ncard ≤ 2 ^ n ∧
      ∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → c i e = rows i e := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases common : ∀ e, ∃ v, ∀ i ∈ X, ∀ j, Denied p onCols tag j i e → v = rows i e
    · choose v agree using common
      refine ⟨fun _ ↦ v,?_,fun i hi j e h ↦ agree e i hi j h⟩
      have sub : (fun _ : I ↦ v) '' X ⊆ {v} := by rintro _ ⟨_,_,rfl⟩; rfl
      exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_singleton]; exact Nat.one_le_pow _ _ (by decide))
    push Not at common
    obtain ⟨e,bad⟩ := common
    obtain ⟨i,hi,j,dj,_⟩ := bad 0
    obtain ⟨l,hl,k,dk,ne⟩ := bad (rows i e)
    have conflict : err j e ≠ err k e := by
      rwa [← consistent i hi j e dj,← consistent l hl k e dk]
    have agree (r) (hr : r ∈ X) (no : tag j (p r) ≠ tag j e) : tag k (p r) = tag k e := by
      by_contra no'
      exact conflict ((consistent r hr j e ⟨dj.1,no⟩).symm.trans (consistent r hr k e ⟨dk.1,no'⟩))
    have lj : tag j (p l) = tag j e := by_contra fun h ↦ dk.2 (agree l hl h)
    have vj : j ∈ varying p tag X :=
      ⟨i,hi,l,hl,fun h ↦ dj.2 (h.trans lj)⟩
    have vk : k ∈ varying p tag X :=
      ⟨l,hl,i,hi,fun h ↦ dk.2 (h.trans (agree i hi dj.2))⟩
    let Y := {r ∈ X | tag j (p r) = tag j e}
    let Z := {r ∈ X | tag j (p r) ≠ tag j e}
    have dy := (drop p tag (Y := Y) (e := e) (fun _ h ↦ h.1) vj (fun _ h ↦ h.2)).trans_le size
    have dz := (drop p tag (Y := Z) (e := e) (fun _ h ↦ h.1) vk
      (fun r h ↦ agree r h.1 h.2)).trans_le size
    have pos : 0 < n := Nat.zero_lt_of_lt dy
    obtain ⟨u,cu,au⟩ := ih (n-1) (by omega) Y (by omega) (fun r h ↦ consistent r h.1)
    obtain ⟨v,cv,av⟩ := ih (n-1) (by omega) Z (by omega) (fun r h ↦ consistent r h.1)
    let c := fun r ↦ if tag j (p r) = tag j e then u r else v r
    refine ⟨c,?_,?_⟩
    · have sub : c '' X ⊆ u '' Y ∪ v '' Z := by
        rintro _ ⟨r,hr,rfl⟩
        by_cases eq : tag j (p r) = tag j e
        · exact .inl ⟨r,⟨hr,eq⟩,by simp [c,eq]⟩
        exact .inr ⟨r,⟨hr,eq⟩,by simp [c,eq]⟩
      refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
        ((Nat.add_le_add cu cv).trans ?_))
      rw [← mul_two,← pow_succ,Nat.sub_add_cancel pos]
    intro r hr a b denied
    by_cases eq : tag j (p r) = tag j e
    · simpa [c,eq] using au r ⟨hr,eq⟩ a b denied
    simpa [c,eq] using av r ⟨hr,eq⟩ a b denied

theorem uniform : Uniform := by
  intro E I C J _ _ p onCols tag rows err X h
  exact reconcile p tag onCols rows err _ X (by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _) h

end GroupOptimization.GeneralDeltaIP.TableEdit
