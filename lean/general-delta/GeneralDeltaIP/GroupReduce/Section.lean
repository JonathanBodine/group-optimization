import GeneralDeltaIP.GroupFresh.Detach
import GeneralDeltaIP.GroupReps.Basic

/-! # Preserving both maxima in the summand containing the grouped section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}
    {U : Rel E M}

theorem Section.between (h : Section T L) (hi : L ≤ U) (lo : U ≤ T) :
    Section U L := by
  obtain ⟨S,rfl⟩ := h
  exact ⟨S,le_antisymm (le_inf hi inf_le_right) (inf_le_inf_right _ lo)⟩

theorem disjoint_pin {H : Set (E ⊕ M)} (le : L ≤ T) (off : Disjoint H (live L)) :
    L ≤ center T H := by
  intro x hx
  exact mem_center_iff.mpr ⟨le hx,fun j hj ↦ by_contra fun n ↦
    Set.disjoint_left.mp off hj ⟨x,hx,n⟩⟩

variable [Fintype M] [Fintype I]

theorem Grouped.between (grp : Grouped T L s r g C) (hi : L ≤ U) (lo : U ≤ T) :
    Grouped U L s r g C := {grp with sectioned := grp.sectioned.between hi lo}

theorem Maximum.between [Fintype E] (mx : Maximum T s r) (grp : Grouped T L s r g C) (hi : L ≤ U)
    (sec : Section T U) : Maximum U s r := by
  choose f act inv using grp.cover
  have rep : Reps L g f := ⟨act,inv⟩
  obtain ⟨h,cl,rank,active',_⟩ := representatives U L s r g C (grp.between hi sec.le) f rep
  refine ⟨⟨_,h,cl,rank,?_⟩,fun Y sy ↦ mx.2 Y (sec.trans sy)⟩
  rw [active',Set.ncard_range_of_injective rep.inj,Nat.card_eq_fintype_card,grp.count]

omit [Fintype M] in
theorem Faithful.mono (h : Faithful T) (le : U ≤ T) : Faithful U :=
  Set.InjOn.mono le h

end GroupOptimization.GeneralDeltaIP.Relations
