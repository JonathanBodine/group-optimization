import GeneralDeltaIP.AstraDisk.Ordered

/-! # Preserving adjacent pairs during a block insertion -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J : Type} {k : I → J} {i j x y : I} {w : J} {A B C : List I}

lemma Splice.close (h : Splice (A ++ [x]) B C)
    (c : Close k ((A ++ [x]) ++ C) w) (nx : k x ≠ w)
    (m : x ∉ A) (new : ∀ i ∈ B, k i ≠ w) :
    Close k ((A ++ [x]) ++ B ++ C) w := by
  have classify (i) (r : i ∈ A ++ [x] ++ B ++ C) (e : k i = w) :
      i ∈ (A ++ [x]) ++ C ∧ loc (A ++ [x] ++ C) i ≠ A.length := by
    have n : i ∉ B := fun l ↦ new i l e
    have old : i ∈ A ++ [x] ++ C := by simp only [List.mem_append] at *; tauto
    refine ⟨old,fun a ↦ nx ?_⟩
    have pos : loc (A ++ [x] ++ C) x = A.length := by
      rw [List.append_assoc]
      exact loc_single m
    exact (loc_inj old (a.trans pos.symm)) ▸ e
  intro i hi j hj a b ij
  obtain ⟨u,nu⟩ := classify _ hi a
  obtain ⟨v,nv⟩ := classify _ hj b
  have t := c _ u _ v a b (h.ordered u v ij)
  have l := h.old u
  have r := h.old v
  simp only [List.length_append,List.length_cons,List.length_nil] at l r
  omega

lemma closePair (ne : x ≠ y)
    (all : ∀ i, k i = w → i = x ∨ i = y) (a : x ∉ A) (b : y ∉ A) :
    Close k (A ++ x :: y :: B) w := by
  have l : loc (A ++ x :: y :: B) x = A.length := loc_single a
  have r : loc (A ++ x :: y :: B) y = A.length + 1 := by
    have p : y ∉ A ++ [x] := by simp [b,ne.symm]
    simpa using (loc_single (B := B) p)
  intro i _ j _ hi hj lt
  rcases all _ hi with rfl|rfl <;> rcases all _ hj with rfl|rfl <;> omega

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
