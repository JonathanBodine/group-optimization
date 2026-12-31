import GeneralDeltaChallenges.DisplayOrient
import GeneralDeltaIP.DisplayScore.Results

/-! # A sink unless two shores both admit a smaller budget -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

theorem shore_parent (S : SignedTree n b k) (home : Fin n → Fin b) (j : Fin k) :
    shore S home (S.tree.parent j) j = branch S home j := by
  have h : S.tree.child j ≠ S.tree.parent j := S.tree.distinct j
  simp [shore,wing,h,branch]

theorem shore_child (S : SignedTree n b k) (home : Fin n → Fin b) (j : Fin k) :
    shore S home (S.tree.child j) j = (branch S home j)ᶜ := by
  ext i
  simp [shore,wing,branch]

theorem forkOrCenter : ForkOrCenter := by
  intro n b k L W S home
  by_cases forked : ∃ j, fork L W (branch S home j)
  · exact .inl forked
  right
  by_contra missing
  unfold ready at missing
  push Not at missing
  choose e inc bad using missing
  have single (j : Fin k) (x y : Fin b) (u : S.incident x j) (v : S.incident y j)
      (a : ¬ clean L W (↑(shore S home x j))) (c : ¬ clean L W (↑(shore S home y j))) :
      x = y := by
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · rfl
    · rw [shore_parent] at a
      rw [shore_child,coe_compl] at c
      exact (forked ⟨_,a,c⟩).elim
    · rw [shore_child,coe_compl] at a
      rw [shore_parent] at c
      exact (forked ⟨_,c,a⟩).elim
    · rfl
  have unique : Injective e := by
    intro x y same
    have h₁ := inc x
    have h₂ := bad x
    rw [same] at h₁ h₂
    exact single (e y) x y h₁ (inc y) h₂ (bad y)
  have hsurj := Finite.surjective_of_injective (S.tree.injective.comp unique)
  obtain ⟨x,hx⟩ := hsurj S.tree.root
  exact S.tree.not_root (e x) hx

theorem forkStep : ForkStep := by
  intro n L W X p q low left right
  exact ⟨(widthBound L W _).trans (Nat.add_le_add_right low _),
    drop _ _ _ _ left,drop _ _ _ _ right⟩

theorem forkCost : ForkCost := by
  intro n L X p q
  cases p <;> cases q <;> simp only [slice, Bool.false_eq_true,ite_false,ite_true]
  · rw [codimSum_cutSum_project]
    omega
  · exact codimSum_cutSum_project_section_le _ _
  · apply (codimSum_triangle _ (cutSum X (project L X) (project L Xᶜ)) _).trans
    rw [codimSum_cutSum_project,codimSum_cutSum,codimSum_self,codimSum_comm,
      codimSum_section_project]
    omega
  rw [codimSum_cutSum_section]
  omega

end GroupOptimization.GeneralDeltaIP.DisplayTree
