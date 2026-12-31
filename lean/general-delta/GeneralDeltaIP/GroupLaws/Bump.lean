import GeneralDeltaIP.GroupLaws.Basic
import GeneralDeltaChallenges.RelationFresh

/-! # One extra binary direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {I : Type} {U : Space I} {x y : Bits I} {i a b : I}

theorem mem_bump : x ∈ bump U y ↔ x ∈ U ∨ ∃ u ∈ U, x = y + u := by
  constructor
  · intro h
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl|rfl
    · exact .inl (by simpa)
    exact .inr ⟨u,hu,by rw [one_smul,add_comm]⟩
  rintro (h|⟨u,hu,rfl⟩)
  · exact (show U ≤ bump U y from le_sup_left) h
  exact Submodule.mem_sup.mpr ⟨u,hu,y,Submodule.mem_span_singleton_self _,add_comm ..⟩

theorem mem_pair : i ∈ support (pair a b) ↔ (i = a ∧ a ≠ b) ∨ (i = b ∧ a ≠ b) := by
  by_cases ab : a = b
  · subst b
    simp [mem_support,pair,show ∀ t : ZMod 2, t + t = 0 by decide]
  by_cases ia : i = a
  · subst i
    simp [mem_support,pair,ab]
  by_cases ib : i = b
  · subst i
    simp [mem_support,pair,ab,Ne.symm ab]
  simp [mem_support,pair,ia,ib]

theorem bump_mem (U : Space I) (y : Bits I) : y ∈ bump U y :=
  mem_bump.mpr (.inr ⟨0,U.zero_mem,(add_zero _).symm⟩)

end GroupOptimization.GeneralDeltaIP.Relations
