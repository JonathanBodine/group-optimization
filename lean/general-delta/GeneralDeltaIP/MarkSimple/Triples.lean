import GeneralDeltaChallenges.MarkStop
import GeneralDeltaIP.MarkThin.Results

/-! # Independence of readings on two marks

The first two positions of each of two marks form a four-label shore
with exactly two votes. Its order is at least four, so every assignment
on these labels lifts to a word. The sum law gives the remaining entries.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Finset Module
open scoped Classical

namespace Distinct

variable {ι C : Type} [Fintype ι] [Fintype C] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι}

theorem assignments (fr : Frame B e) {c d : C} (ne : c ≠ d) (a b : ZMod 2) :
    ∃ x ∈ B, x (e c 0) = a ∧ x (e c 1) = b ∧ ∀ j, x (e d j) = 0 := by
  let S : Set ι := {e c 0,e c 1,e d 0,e d 1}
  have eq : side e univ S = {c,d} := by
    ext t
    rw [side,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,vote⟩
      by_contra! different
      have out (j) : e t j ∉ S := by
        simp [S,fr.separate t (mem_univ _) c (mem_univ _) different.1,
          fr.separate t (mem_univ _) d (mem_univ _) different.2]
      simp [votes,out] at vote
    rintro (rfl | rfl)
    · exact ⟨mem_univ _,Or.inl (by simp [S])⟩
    exact ⟨mem_univ _,Or.inl (by simp [S])⟩
  have card : (side e univ S).card = 2 := by simp [eq,ne]
  have count := Thinning.partition e univ S
  rw [card_univ] at count
  have link := fr.links S
  have := fr.many
  have lower : 4 ≤ cutOrder B S := by omega
  have dc (i j) := fr.separate d (mem_univ _) c (mem_univ _) ne.symm i j
  have cd (i j) := (dc j i).symm
  have diff (u : C) : e u 0 ≠ e u 1 := (fr.inj u).ne (by decide)
  have size : Fintype.card S = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    simp [S,cd,diff]
  have top : project B S = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_pi,size]
    exact lower.trans (cutOrder_le_finrank_project B S)
  let y (i : ι) := if i = e c 0 then a else if i = e c 1 then b else 0
  have mem : restrictCoords (ZMod 2) S y ∈ project B S := by rw [top]; exact Submodule.mem_top
  obtain ⟨x,hx,val⟩ := mem_project.mp mem
  have read (i) (hi : i ∈ S) : x i = y i := congrFun val ⟨i,hi⟩
  have d0 : x (e d 0) = 0 := by rw [read _ (by simp [S])]; simp [y,dc]
  have d1 : x (e d 1) = 0 := by rw [read _ (by simp [S])]; simp [y,dc]
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [read _ (by simp [S])]; simp [y]
  · rw [read _ (by simp [S])]; simp [y,(diff c).symm]
  intro j
  fin_cases j
  · exact d0
  · exact d1
  exact (fr.sums d x hx).trans (by rw [d0,d1,zero_add])

end Distinct

theorem tripleTest : TripleTest := by
  intro ι C _ _ B e fr
  constructor
  · intro c
    have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by have := fr.many; omega)
    obtain ⟨d,ne⟩ := exists_ne c
    refine ⟨fr.inj c,fun a b z ↦ ?_⟩
    constructor
    · rintro ⟨x,hx,rfl,rfl,rfl⟩
      exact fr.sums c x hx
    rintro rfl
    obtain ⟨x,hx,x0,x1,_⟩ := Distinct.assignments fr ne.symm a b
    exact ⟨x,hx,x0,x1,by rw [fr.sums c x hx,x0,x1]⟩
  intro c d ne i j
  obtain ⟨x,hx,x0,x1,zero⟩ := Distinct.assignments fr ne 1 0
  obtain ⟨y,hy,y0,y1,dead⟩ := Distinct.assignments fr ne 0 1
  fin_cases i
  · exact ⟨x,hx,by simpa [zero] using (show x (e c 0) ≠ 0 by simp [x0])⟩
  · exact ⟨y,hy,by simpa [dead] using (show y (e c 1) ≠ 0 by simp [y1])⟩
  exact ⟨x,hx,by change x (e c 2) ≠ _; simp [fr.sums c x hx,x0,x1,zero]⟩

end GroupOptimization.GeneralDeltaIP.Mark
