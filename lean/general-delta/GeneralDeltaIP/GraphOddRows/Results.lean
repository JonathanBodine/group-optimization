import GeneralDeltaChallenges.GraphParity

/-! # Signed incidence exceptions after reduction modulo two -/

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Gain.Reading
open Stable.Box (act)
open scoped Classical

private theorem simple_indicator {n : ℕ} (S : Finset (Fin n)) :
    Simple (fun j ↦ if j ∈ S then 1 else 0) ↔ S.card ≤ 2 := by
  constructor
  · intro h
    rcases h with zero | ⟨i,one⟩ | ⟨i,k,_,two⟩
    · have empty : S = ∅ := eq_empty_of_forall_notMem fun j hj ↦ by
        simpa [hj] using congrFun zero j
      simp [empty]
    · have sub : S ⊆ {i.1} := by
        intro j hj
        rw [mem_singleton]
        by_contra ne
        simpa [hj,unit,ne] using congrFun one j
      exact (card_le_card sub).trans (by simp)
    have sub : S ⊆ {i.1,k.1} := by
      intro j hj
      by_contra bad
      simp only [mem_insert,mem_singleton,not_or] at bad
      simpa [hj,unit,bad.1,bad.2] using congrFun two j
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  intro small
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with zero | one | two
  · exact Or.inl (by funext j; simp [card_eq_zero.mp zero])
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    exact Or.inr (Or.inl ⟨(i,true),by funext j; simp [unit,act]⟩)
  obtain ⟨i,k,ne,rfl⟩ := card_eq_two.mp two
  refine Or.inr (Or.inr ⟨(i,true),(k,true),ne,?_⟩)
  funext j
  by_cases h : j = i
  · simp [h,ne,unit,act]
  simp [h,unit,act]

theorem oddRows : OddRows := by
  intro m n A
  have eq (e : Fin m) : residue A e = fun j ↦
      if j ∈ (univ.filter fun k ↦ Odd (A e k)) then (1 : ℤ) else 0 := by
    funext j
    simp only [residue,Matrix.of_apply,mem_filter,mem_univ,true_and]
    split
    · next h => obtain ⟨k,hk⟩ := h; omega
    next h =>
      by_contra ne
      exact h ⟨A e j / 2,by omega⟩
  ext e
  simp only [Core.exceptions,oddExceptions,mem_filter,mem_univ,true_and]
  rw [eq,simple_indicator,not_le]

end GroupOptimization.GeneralDeltaIP.GraphGuide
