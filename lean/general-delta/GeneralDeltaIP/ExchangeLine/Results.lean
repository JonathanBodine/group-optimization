import GeneralDeltaChallenges.ExchangeLine
import GeneralDeltaIP.TimedData.Results

/-! # Transferring a finite contact bound to an integer line -/

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Timed Console

theorem sectionLine : Section := by
  intro R C S T E A p q e good line d n
  refine ⟨Timed.restrict A (Sum.elim (p ∘ positions d) e) id good, ?_⟩
  intro i j
  change A.jump (p (positions d i)) (q (positions d j)) =
    if i = j.castSucc ∨ i = j.succ then 1 else 0
  have test := line (positions d i) (positions d j)
  simp only [positions] at test
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split
  · exact test.mpr (by omega)
  · exact ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_right
      (fun one ↦ by have := test.mp one; omega)

theorem window : Window := by
  intro b x y le
  refine ⟨x - b, b + (y-x).toNat + b, ⟨b, by omega⟩, ⟨b + (y-x).toNat, by omega⟩, ?_⟩
  simp only [positions, room]
  omega

theorem contactBoundOf (finite : FiniteContact) : Alignment.ContactBound := by
  intro R C S T _ _ A good p q line c i j hi hj
  obtain ⟨b, bound⟩ := finite (S := S) (T := T)
  have ordered (x y : ℤ) (le : x ≤ y) (first : A.jump (p x) c = 1)
      (last : A.jump (p y) c = 1) : y ≤ x + 1 := by
    obtain ⟨d, n, u, v, left, right, space⟩ := window b x y le
    obtain ⟨valid, path⟩ := sectionLine A p q Empty.elim good line d n
    rw [← left] at first
    rw [← right] at last
    have close := bound _ _ valid path c u v space first last
    unfold positions at left right
    omega
  rw [abs_le]
  rcases le_total i j with le | le
  · have := ordered i j le hi hj
    omega
  · have := ordered j i le hj hi
    omega

end GroupOptimization.GeneralDeltaIP.Exchange
