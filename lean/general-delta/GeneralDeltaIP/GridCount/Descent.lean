import GeneralDeltaIP.GridCount.Basic

/-! # Descending through the ranks of families of good flats -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

namespace Averaging

def GrowthAt (n j c : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F : Set (Set E)),
    OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

theorem lower (loss : LossBounds) (next : GrowthAt n (j+1) c) {U : Space E} {F : Set (Set E)}
    (excluded : OmitBoth n U)
    (family : Quality U j F) :
    (above U j F).ncard ≤ (2 ^ (j+1) + flatCost (j+2) * c) * F.ncard := by
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨up,small⟩ := upperQuality U j F family
  have bound := upper loss rep up.1 (next U _ excluded up)
  have large := (loss U j F D family.1 rep).1
  by_contra! fail
  have ne : D.Nonempty := by
    by_contra! empty
    have none : totalLoss U F D = 0 := by simp [totalLoss,empty]
    omega
  have bad := strict U ne fail (fun e he ↦ (Set.ncard_le_ncard (small e).2).trans
    (lower loss next (paddedExclusion n U {e} excluded).1 (small e).1))
  exact bad.not_ge (bound.trans (Nat.mul_le_mul_left _ large))
termination_by finrank (ZMod 2) U
decreasing_by exact small_pin U (rep_live rep he)

theorem descend (loss : LossBounds) (n j : ℕ) : ∃ c, GrowthAt n j c := by
  let K := (n+1)^2 + 2 ^ ((n+1)^2)
  by_cases high : K ≤ j
  · refine ⟨0,?_⟩
    intro E _ U F excluded family
    have empty : above U j F = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro Q h
      have le := goodLimit n U Q excluded ((upperQuality U j F family).1.2 Q h)
      rw [h.2.1] at le
      exact (not_lt.mpr high) le
    simp [empty]
  obtain ⟨c,next⟩ := descend loss n (j+1)
  exact ⟨_,fun _ _ excl fam ↦ lower loss next excl fam⟩
termination_by ((n+1)^2 + 2 ^ ((n+1)^2)) - j
decreasing_by unfold K at high; omega

end Averaging

theorem growthBound_of_loss (loss : LossBounds) : GrowthBound := by
  intro n _ j _
  exact Averaging.descend loss n j

end GroupOptimization.GeneralDeltaIP.Grid
