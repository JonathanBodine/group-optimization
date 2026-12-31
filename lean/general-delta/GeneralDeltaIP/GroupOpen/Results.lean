import GeneralDeltaIP.GroupOpen.Project
import GeneralDeltaIP.TestPivot.All

/-! # Opening the group parities preserves pair generation after any pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}
    {D Z : Set E} {P Q : E → Set M}

variable [Fintype E] [Fintype M] [Fintype I]

theorem Grouped.readings (grp : Grouped T L s r g C) (even : EvenMarks T)
    (mx : Maximum T s r) (all : active L = Set.univ) : ∃ P, Readings L g P := by
  have ex : ∀ d, ∃ F, d ∉ pureSet L g → Typed L g d F := by
    intro d
    rcases readLaws T L s r g C d even mx grp all with pure|⟨i,F,lit⟩
    · refine ⟨∅,fun h ↦ ?_⟩
      have dead : d ∈ rest L := by_contra fun n ↦ h ⟨pure,n⟩
      exact ⟨fun u hu ↦ (dead u hu).trans (parity_empty _).symm,.inl rfl⟩
    exact ⟨F,fun _ ↦ ⟨lit.2,.inr ⟨i,lit.1⟩⟩⟩
  choose P h using ex
  exact ⟨P,h⟩

theorem opening : Opening := by
  intro E M I _ _ _ T L s r g C even mx grp all
  obtain ⟨P,read⟩ := grp.readings even mx all
  refine ⟨P,read,?_,fun S ↦ openingRank T L s r g C P S grp all read⟩
  intro D dis
  have eq : attainable (opened T P) D = tests T D ∅ P := by
    ext z
    simp [mem_attainable,mem_tests,mem_pinned]
  rw [eq,blank_eq,Set.empty_union]
  apply allTests T L s r g C _ _ P even mx grp all
  constructor
  · rintro d ⟨hd,hf⟩ x hx
    rw [(read d (Set.disjoint_left.mp dis hd)).1 x hx,hf,parity_empty]
  rintro d ⟨hd,hf⟩
  have typed := read d (Set.disjoint_left.mp dis hd)
  obtain ⟨i,prop⟩ := typed.2.resolve_left hf
  exact ⟨i,prop,typed.1⟩

end GroupOptimization.GeneralDeltaIP.Relations
