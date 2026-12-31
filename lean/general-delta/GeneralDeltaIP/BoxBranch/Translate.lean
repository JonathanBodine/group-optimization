import GeneralDeltaChallenges.BoxFinish
import GeneralDeltaIP.BoxRounding.Results

/-! # Rounding up one bit per coordinate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open Matrix GroupSFM GroupSFM.Machine
open Clause (Literal)

variable {n m : ℕ} {C : System (Fin n)} {x t w : Fin n → ℤ} {L : Labelling.{0} n}

theorem tag_choose {H : Type} [AddCommGroup H] (l : Fin n → H) (t : Fin n → ℤ)
    (b : Fin n → Bool) :
    tag l (choose t b) = tag l (floor t) + Clause.value l b := by
  unfold tag Clause.value
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : b i <;> simp [choose,option,h,add_smul]

theorem profit_choose (w t : Fin n → ℤ) (b : Fin n → Bool) :
    w ⬝ᵥ choose t b = w ⬝ᵥ floor t + Clause.value w b := by
  unfold dotProduct Clause.value
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : b i <;> simp [choose,option,h,mul_add]

theorem feasible_choose (C : System (Fin n)) (L : Labelling.{0} n) (t : Fin n → ℤ)
    (b : Fin n → Bool) :
    Clause.feasible (rounding C t) (shift L t) b ↔
      feasible C L (choose t b) ∧ ∀ i, b i = true → t i % 2 = 1 := by
  unfold Clause.feasible feasible
  rw [roundingExact,tag_choose]
  change ((_ ∧ _) ∧ Clause.value L.γ b = L.r - tag L.γ (floor t)) ↔ _
  rw [eq_sub_iff_add_eq',and_right_comm]

theorem fromBits : FromBits := by
  intro n C w L t a opt
  let b := fun i ↦ decide (i ∈ a.chosen)
  refine ⟨fun h ↦ ((feasible_choose _ _ _ _).mp (opt.1 h)).1, ?_⟩
  intro x hx h
  obtain ⟨p,rfl,allowed⟩ := near _ _ h
  obtain ⟨ok,le⟩ := opt.2 p ((feasible_choose _ _ _ p).mpr ⟨hx,allowed⟩)
  refine ⟨ok,?_⟩
  change w ⬝ᵥ choose t p ≤ w ⬝ᵥ choose t b
  rw [profit_choose,profit_choose]
  exact add_le_add_right le _

end GroupOptimization.GeneralDeltaIP.Stable.Box
