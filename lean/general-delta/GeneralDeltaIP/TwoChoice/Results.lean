import GeneralDeltaChallenges.TwoChoice

/-! # Choosing literals by lexicographic comparison of their predecessors -/

namespace GroupOptimization.GeneralDeltaIP.TwoChoice

open Finset Stable
open scoped Classical

variable {m n : ℕ} {A B C D : Finset (Fin m)}
    {H : Node (Fin n) → Node (Fin n) → Prop} {x y : Node (Fin n)}
    {u : Fin n → Bool}

private theorem total (ne : A ≠ B) : wins A B ∨ wins B A := by
  let S := A \ B ∪ B \ A
  have nonempty : S.Nonempty := by
    by_contra h
    apply ne
    ext i
    exact ⟨fun ha ↦ by_contra fun hb ↦ h ⟨i,mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha,hb⟩))⟩,
      fun hb ↦ by_contra fun ha ↦ h ⟨i,mem_union.mpr (.inr (mem_sdiff.mpr ⟨hb,ha⟩))⟩⟩
  let i := S.min' nonempty
  have first (j) (lt : j < i) : j ∉ S := fun hj ↦ lt.not_ge (S.min'_le j hj)
  rcases mem_union.mp (S.min'_mem nonempty) with h | h
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact Or.inl ⟨i,ha,hb,fun j hj lt ↦ by_contra fun hja ↦
      first j lt (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hj,hja⟩)))⟩
  obtain ⟨hb,ha⟩ := mem_sdiff.mp h
  exact Or.inr ⟨i,hb,ha,fun j hj lt ↦ by_contra fun hjb ↦
    first j lt (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hj,hjb⟩)))⟩

private theorem asymmetric (h : wins A B) : ¬ wins B A := by
  obtain ⟨i,hi,ni,fi⟩ := h
  rintro ⟨j,hj,nj,fj⟩
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact ni (fj i hi lt)
  · exact ni hj
  exact nj (fi j hj gt)

private theorem grow (h : wins A B) (left : A ⊆ C) (right : D ⊆ B) : wins C D := by
  obtain ⟨i,hi,ni,first⟩ := h
  exact ⟨i,left hi,fun hh ↦ ni (right hh),fun j hj lt ↦ left (first j (right hj) lt)⟩

private theorem past_mono (edge : (x,y) ∈ arrows H) : past H x ⊆ past H y := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,.tail (mem_filter.mp hi).2 edge⟩

private theorem forced (sat : avoids H u) (path : CanReach (arrows H) x y)
    (start : x.2 = u x.1) : y.2 = u y.1 := by
  induction path with
  | refl => exact start
  | @tail a b _ edge ih =>
    by_contra ne
    have pos : a = (a.1,u a.1) := Prod.ext rfl ih
    have neg : opposite b = (b.1,u b.1) := by
      refine Prod.ext rfl ?_
      change (!b.2) = u b.1
      exact (by decide : ∀ x y : Bool, x ≠ y → (!x) = y) _ _ ne
    have clash : H a (opposite b) ∨ H (opposite b) a := (mem_filter.mp edge).2
    rw [neg,pos] at clash
    exact clash.elim (sat _ _) (sat _ _)

private theorem distinct (sat : avoids H u) (i : Fin n) :
    past H (i,true) ≠ past H (i,false) := by
  intro eq
  have same : past H (i,u i) = past H (i,!(u i)) := by
    cases u i
    · exact eq.symm
    exact eq
  obtain ⟨j,hj⟩ := (literals n).e.surjective (i,u i)
  have mem : j ∈ past H (i,u i) := mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact .refl⟩
  rw [same] at mem
  have path := (mem_filter.mp mem).2
  rw [hj] at path
  have bad : (!(u i)) = u i := forced sat path rfl
  simp at bad

private theorem picked (sat : avoids H u) (i : Fin n) :
    wins (past H (i,pick H i)) (past H (opposite (i,pick H i))) := by
  by_cases h : wins (past H (i,true)) (past H (i,false))
  · rw [pick,decide_eq_true h]
    exact h
  rw [pick,decide_eq_false h]
  exact (total (distinct sat i)).resolve_left h

theorem correct : Correct := by
  intro n H
  refine ⟨?_,fun h ↦ ⟨_,h⟩⟩
  rintro ⟨u,sat⟩ i j clash
  let x := (i,pick H i)
  let y := (j,pick H j)
  have inv (a : Node (Fin n)) : opposite (opposite a) = a := by simp [opposite]
  have xy : (x,opposite y) ∈ arrows H := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inl (by change H x (opposite (opposite y)); rw [inv]; exact clash)⟩
  have yx : (y,opposite x) ∈ arrows H := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inr (by change H (opposite (opposite x)) y; rw [inv]; exact clash)⟩
  exact asymmetric (picked sat j) (grow (picked sat i) (past_mono xy) (past_mono yx))

end GroupOptimization.GeneralDeltaIP.TwoChoice
