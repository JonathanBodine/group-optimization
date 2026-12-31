import GeneralDeltaChallenges.WingBudget
import GeneralDeltaIP.WingParts.Basic
import GeneralDeltaIP.SwitchPieces.Results

/-! # Charging block costs to individual pieces

Each private circuit belongs to one block. For the prescribed polarity
of that block the charge vanishes on mass-two exports, so the mass
deficit pays for the whole cost.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {N h r : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {x : Fin N → ℤ} {f : J → Fin N → ℤ}

theorem Wings.cost_of_part (D : Wings I M P) (η : I → Fin r → ℤ)
    {b : I} (part : Part D.owner b x) :
    D.cost x η = |η b ⬝ᵥ (P *ᵥ x)| := by
  unfold cost value
  rw [sum_eq_single_of_mem b (mem_univ b)]
  · have eq : portion D.owner b x = x := by
      funext i
      by_cases hi : D.owner i = b
      · simp [portion, hi]
      simp [portion, hi, part i hi]
    rw [eq]
  intro a _ ne
  have eq : portion D.owner a x = 0 := by
    funext i
    by_cases hi : D.owner i = a
    · simp [portion, part i (hi ▸ ne : D.owner i ≠ b)]
    simp [portion, hi]
  simp [eq]

theorem Wings.cost_le_sum (D : Wings I M P) (η : I → Fin r → ℤ) (sum : ∑ j, f j = x) :
    D.cost x η ≤ ∑ j, D.cost (f j) η := by
  unfold cost value
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun b _ ↦ ?_
  have eq : portion D.owner b x = ∑ j, portion D.owner b (f j) := by
    rw [← sum]
    funext i
    by_cases hi : D.owner i = b <;> simp [Finset.sum_apply, portion, hi]
  rw [eq, mulVec_sum, dotProduct_sum]
  exact abs_sum_le_sum_abs _ _

theorem Wings.cost_le_deficit (D : Wings I M P)
    (pieces : ∀ j, Piece M (f j)) (sum : ∑ j, f j = x) :
    D.cost x D.polarity ≤ ∑ j, (2 - mass (P *ᵥ f j)) := by
  refine (D.cost_le_sum _ sum).trans (sum_le_sum fun j _ ↦ ?_)
  obtain ⟨b, part⟩ := D.owner_of_circuit (pieces j).2
  rw [D.cost_of_part _ part]
  obtain ⟨_, ⟨small, _⟩, zero⟩ := D.exports b _ (pieces j).2 part
  by_cases full : mass (P *ᵥ f j) = 2
  · simp [zero full, full]
  exact (abs_dot_le (D.signs b) _).trans (by omega)

theorem Wings.cost_le_exports (D : Wings I M P) (η : Fin r → ℤ)
    (pieces : ∀ j, Piece M (f j)) (sum : ∑ j, f j = x) :
    D.cost x (fun _ ↦ η) ≤ ∑ j, |η ⬝ᵥ (P *ᵥ f j)| := by
  refine (D.cost_le_sum _ sum).trans (sum_le_sum fun j _ ↦ ?_)
  obtain ⟨_, part⟩ := D.owner_of_circuit (pieces j).2
  exact le_of_eq (D.cost_of_part _ part)

end GroupOptimization.GeneralDeltaIP.Flow
