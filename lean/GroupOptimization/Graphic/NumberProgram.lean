import GroupOptimization.Graphic.Number
import GroupOptimization.Minimization.Selection

/-!
# Bounded search for a retained row by its rank
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Finset Graphic

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {S : ∀ u, Finset (Fin (n u))}

theorem belowMask {a : ∀ u, Fin (n u)} (hs : SP E (fun u ↦ .mask (S u)))
    (ha : SP E (fun u ↦ .idx (a u))) :
    SP E (fun u ↦ .mask ((S u).filter fun b ↦ b < a u)) := by
  refine hs.len.mask fun _ l hb ↦ ?_
  exact (((hs.pull l).mem hb).conj (hb.lt (ha.pull l))).iff fun _ ↦ by rw [mem_filter]; rfl

theorem nthMask {i : ∀ u, Fin (S u).card} (hs : SP E (fun u ↦ .mask (S u)))
    (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .idx (Graphic.nth (S u) (i u))) := by
  let R := fun u (a : Fin (n u)) ↦ a = Graphic.nth (S u) (i u)
  have h (u) : ∃ a, R u a := ⟨_,rfl⟩
  refine (hs.len.selectIndex (R := R) h ?_).congr fun u ↦ ?_
  · intro _ l ha
    have hk := (hs.pull l).belowMask ha
    exact (((hs.pull l).mem ha).conj (hk.card.eq (hi.pull l))).iff
      fun i ↦ (nth_iff _ _ _).symm
  · rw [show pick (h u) = Graphic.nth (S u) (i u) from pick_spec (h u)]

end GroupOptimization.GroupSFM.Machine.Run
