import GeneralDeltaIP.GroupExpose.Results
import GeneralDeltaIP.GroupExchange.Update

/-! # Stabilizing the pins at a fixed pure set

Maximize the number of pins already zero on the grouped section.
A nonzero residual at an unpaired type permits an exchange which
keeps the pure set and makes another pin identically zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Block Wing
open scoped Classical

namespace Stabilizing

variable {E M I : Type} [Fintype M] {T L : Rel E M} {d : E} {g : M → I}

theorem blank (h : d ∈ rest L) : Typed L g d ∅ :=
  ⟨fun x hx ↦ (h x hx).trans (parity_empty _).symm,.inl rfl⟩

variable [Fintype E] [Fintype I] {s r : ℕ} {C : Space I}
    {F : Set M} {i j : I} {y : Bits (E ⊕ M)}

theorem pure_subset (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g d i F) (absent : ¬ ∃ e, Literal L g e i (fiber g i \ F))
    (more : OneMore T L y) (hit : residual d F y = 1)
    (next : Grouped T (pivot L y d) s r (transfer g F j) C)
    (full : active (pivot L y d) = Set.univ) :
    pureSet (pivot L y d) (transfer g F j) ⊆ pureSet L g := by
  intro e he
  have exclude (G) (typed : Typed L g e G) (ne : G ≠ fiber g i \ F) : False :=
    Typed.not_pure next full (update T L s r g C y d i F even mx grp all more lit hit
      j next full e G typed ne) he
  rcases readLaws T L s r g C e even mx grp all with pure|⟨k,G,hg⟩
  · refine ⟨pure,fun old ↦ exclude ∅ (blank old) ?_⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp lit.1.2.2
    have ne : (fiber g i \ F).Nonempty := ⟨a,ha,out⟩
    exact (Set.nonempty_iff_ne_empty.mp ne).symm
  exfalso
  refine exclude G ⟨hg.2,.inr ⟨k,hg.1⟩⟩ ?_
  rintro rfl
  obtain ⟨a,ha⟩ := hg.1.1
  have eq : k = i := (show g a = k from hg.1.2.1 ha).symm.trans ha.1
  exact absent ⟨e,eq ▸ hg⟩

theorem grow (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g d i F) {D : Set E} (hd : d ∈ D)
    (pin : y ∈ pinned T (D ∩ rest L)) :
    D ∩ rest L ⊂ D ∩ rest (pivot L y d) := by
  constructor
  · rintro e ⟨he,zero⟩
    refine ⟨he,fun z hz ↦ ?_⟩
    rcases mem_bump.mp hz.1 with old|⟨w,hw,rfl⟩
    · exact zero z old
    rw [Pi.add_apply,(mem_center_iff.mp pin).2 _ ⟨e,⟨he,zero⟩,rfl⟩,zero w hw,add_zero]
  intro le
  have old : d ∈ rest L :=
    (le ⟨hd,fun _ hz ↦ (mem_center_iff.mp hz).2 _ rfl⟩).2
  have eq := unique T L s r g C d F ∅ grp all ⟨lit.2,.inr ⟨i,lit.1⟩⟩ (blank old)
  exact Set.nonempty_iff_ne_empty.mp lit.1.1 eq

end Stabilizing

theorem stabilize : Stabilize := by
  intro E M I _ _ _ T L s r g C even mx grp all minimal D _
  let choices := univ.filter fun S : Set E ↦
    ∃ L' g', Grouped T L' s r g' C ∧ active L' = Set.univ ∧
      pureSet L' g' = pureSet L g ∧ D ∩ rest L' = S
  have ne : choices.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,L,g,grp,all,rfl,rfl⟩⟩
  obtain ⟨S,mem,best⟩ := choices.exists_max_image Set.ncard ne
  obtain ⟨H,h,groups,full,same,rfl⟩ := (mem_filter.mp mem).2
  refine ⟨H,h,groups,full,same,?_⟩
  intro d hd i F lit absent x hx
  by_contra nz
  obtain ⟨y,pin,more,hit⟩ := exposeResidual T H groups.sectioned full
    (D ∩ rest H) Set.inter_subset_right d F lit.2 ⟨x,hx,nz⟩
  obtain ⟨j,next,act⟩ := exchange T H s r h C y d i F even mx groups full more lit hit
  have sub := Stabilizing.pure_subset even mx groups full lit absent more hit next act
  rw [same] at sub
  have eq := Set.eq_of_subset_of_ncard_le sub (minimal _ _ next act)
  have bound := best (D ∩ rest (pivot H y d))
    (mem_filter.mpr ⟨mem_univ _,_,_,next,act,eq,rfl⟩)
  exact (Set.ncard_lt_ncard (Stabilizing.grow groups full lit hd pin)).not_ge bound

end GroupOptimization.GeneralDeltaIP.Relations
