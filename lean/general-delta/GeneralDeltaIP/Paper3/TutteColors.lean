import GeneralDeltaIP.Paper3.TutteChoose

/-!
# Connectivity in the ordinary columns is invariant under their pivots
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}


def Linked (B : Matrix I J (ZMod 2)) (S : Set J) (a b : I) :=
  ∀ p, Fixed B S p → p a = p b

def Separates (B : Matrix I J (ZMod 2)) (S : Set J) (a b : I) (p : Bits I) :=
  Fixed B S p ∧ p a = 0 ∧ p b = 1

theorem separate {S : Set J} (h : ¬ Linked B S a b) : ∃ p, Separates B S a b p := by
  unfold Linked at h
  push Not at h
  obtain ⟨p,col,ne⟩ := h
  refine ⟨fun i ↦ p i + p a,fun j hj i u l v ↦ congrArg (· + p a) (col j hj i u l v),
    CharTwo.add_self_eq_zero _,?_⟩
  exact (by decide : ∀ s t : ZMod 2, s ≠ t → t+s=1) _ _ ne

theorem nz_bit {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) x h

theorem binary_entry (u : B x c ≠ 0) (i j) :
    pivot B x c i j =
      if i = x ∨ j = c then B i j else B i j + B i c * B x j := by
  have eq := nz_bit u
  simp only [pivot,of_apply,eq,one_mul,CharTwo.neg_eq,sub_eq_add_neg]
  split_ifs <;> first | solve | tauto | subst_vars; simp [eq]

theorem binary_twice (u : B x c ≠ 0) : pivot (pivot B x c) x c = B := by
  have u' : pivot B x c x c ≠ 0 := by rw [binary_entry u,ite_eq_left (.inl rfl)]; exact u
  ext i j
  rw [binary_entry u',binary_entry u,binary_entry u i c,binary_entry u x j]
  simp only [or_true,true_or,ite_true]
  split
  · rfl
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem pivot_fixed {S : Set J} {p : Bits I} (u : B x c ≠ 0) (hit : c ∈ S)
    (h : Fixed B S p) : Fixed (pivot B x c) S p := by
  have old (i j) (live : pivot B x c i j ≠ 0) :
      ∃ t, B t j ≠ 0 ∧ p i = p t := by
    by_cases yes : B i j ≠ 0
    · exact ⟨i,yes,rfl⟩
    rw [binary_entry u,not_ne_iff.mp yes] at live
    split at live
    · contradiction
    rw [zero_add] at live
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp live
    exact ⟨x,r,h c hit i l x u⟩
  intro j hj i l y r
  obtain ⟨a,ha,ea⟩ := old i j l
  obtain ⟨b,hb,eb⟩ := old y j r
  exact ea.trans ((h j hj a ha b hb).trans eb.symm)

theorem Controls.pivot {D : Set J} (ctl : Controls B D)
    (u : B x c ≠ 0) (hit : c ∈ D) : Controls (Tutte.pivot B x c) D := by
  intro p h
  have u' : Tutte.pivot B x c x c ≠ 0 := by rw [binary_entry u,ite_eq_left (.inl rfl)]; exact u
  have hh := pivot_fixed u' hit h
  rw [binary_twice u] at hh
  exact pivot_fixed u (Set.mem_univ _) (ctl p hh)

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
