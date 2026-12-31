import GeneralDeltaIP.GroupOpen.Rank
import GeneralDeltaIP.TestPivot.Basic

/-! # The opening projected onto any set avoiding pure positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem openingRank : OpeningRank := by
  intro E M I _ _ _ T L s r g C P S grp all choices off
  let p := restrictCoords (ZMod 2) S
  have le : ∀ z, collapse g z ∈ C → (p.comp (pattern P)) z ∈ project T S := by
    intro z hz
    obtain ⟨x,hx,eq⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) hz
    refine ⟨x,grp.le hx,?_⟩
    funext a
    rcases a with ⟨d|m,ha⟩
    · have nd : d ∉ pureSet L g := fun h ↦ Set.disjoint_left.mp off ha ⟨d,h,rfl⟩
      change x (.inl d) = parity (P d) z
      rw [(choices d nd).1 x hx,eq]
    exact congrFun eq m
  have h := free_rank (project T S) C _ (collapse g) le
  rw [grp.count,grp.rank,LinearMap.range_comp] at h
  rw [project,opened,Submodule.map_sup]
  exact h

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}
    {D Z : Set E} {P Q : E → Set M}

variable [Fintype M]

theorem marks_pattern (P : E → Set M) (z : Bits M) :
    marks E M (pattern P z) = z := rfl

theorem mem_attainable : z ∈ attainable (opened T P) D ↔
    ∃ x ∈ T, ∀ d ∈ D, residual d (P d) x = parity (P d) z := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨mem,pin⟩ := mem_pinned.mp hw
    obtain ⟨x,hx,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp mem
    refine ⟨x,hx,fun d hd ↦ ?_⟩
    have eq : x (.inl d) + parity (P d) u = 0 := pin d hd
    rw [residual_apply,sum_zero.mp eq,map_add,marks_pattern,map_add,add_comm]
  rintro ⟨x,hx,he⟩
  let u := z - marks E M x
  refine ⟨x + pattern P u,mem_pinned.mpr ⟨Submodule.mem_sup.mpr ⟨_,hx,_,⟨u,rfl⟩,rfl⟩,
    fun d hd ↦ ?_⟩,?_⟩
  · change x (.inl d) + parity (P d) (z - marks E M x) = 0
    rw [map_sub,← he d hd,residual_apply,add_sub_cancel_right,double_zero]
  rw [map_add,marks_pattern,add_comm,sub_add_cancel]

end GroupOptimization.GeneralDeltaIP.Relations
