import GeneralDeltaIP.GroupExchange.Basic
import GeneralDeltaIP.GroupThin.Results
import GeneralDeltaIP.GroupNested.Results
import GeneralDeltaIP.GroupUnique.Results
import GeneralDeltaIP.GroupRead.Results

/-! # Literal types survive exchange away from one complementary type -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}

theorem proper.transfer_self (h : proper g i F) (onto : Surjective g) (j : I) :
    proper (transfer g F j) j F := by
  refine ⟨h.1,fun a ha ↦ show transfer g F j a = j by simp [transfer,ha],?_⟩
  have spare : ∃ b ∉ F, g b = j := by
    by_cases eq : j = i
    · subst j
      obtain ⟨b,hb,n⟩ := Set.not_subset.mp h.2.2
      exact ⟨b,n,hb⟩
    obtain ⟨b,hb⟩ := onto j
    exact ⟨b,fun n ↦ eq (hb.symm.trans (h.2.1 n)),hb⟩
  obtain ⟨b,n,hb⟩ := spare
  exact fun sub ↦ n (sub (show transfer g F j b = j by simp [transfer,n,hb]))

theorem proper.nested [Fintype E] [Fintype M] [Fintype I] (even : EvenMarks T)
    (mx : Maximum T s r) (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (hf : Literal L g d i F) (hg : Literal L g e j G) :
    F ⊆ G ∨ G ⊆ F ∨ Disjoint F G := by
  by_cases eq : i = j
  · subst j
    exact Relations.nested T L s r g C d e i F G even mx grp all hf hg
  exact .inr (.inr (Set.disjoint_left.mpr fun a ha hb ↦ eq
    ((show g a = i from hf.1.2.1 ha).symm.trans (hg.1.2.1 hb))))

theorem Grouped.onto [Fintype M] [Fintype I] (grp : Grouped T L s r g C) : Surjective g := by
  intro i
  obtain ⟨a,_,h⟩ := grp.cover i
  exact ⟨a,h⟩

theorem update : Update := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all _ lit hit j grp' all' e G old diff
  have read := old.1.pivot lit.2 hit
  refine ⟨read,?_⟩
  rcases old.2 with rfl|⟨k,hk⟩
  · by_cases h : residual e ∅ y = 0
    · exact .inl (by simp [changeSet,h])
    right
    refine ⟨j,?_⟩
    have eq : changeSet (∅ : Set M) F (residual e ∅ y) = F := by
      rw [changeSet,ite_eq_right h]
      ext a
      change (a ∈ (∅ : Set M) ∧ a ∉ F ∨ a ∈ F ∧ a ∉ (∅ : Set M)) ↔ _
      simp
    rw [eq]
    exact lit.1.transfer_self grp.onto j
  exact thinTransfer g i j k F G _ grp.onto lit.1 hk
    (proper.nested even mx grp all lit (show Literal L g e k G from ⟨hk,old.1⟩))
    diff (read.thin even mx grp' all')

end GroupOptimization.GeneralDeltaIP.Relations
