import GeneralDeltaChallenges.StableLP

/-! # Reading the three types of inequalities -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

theorem lower_row (x : V → ℚ) (i : V) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) (.inl i) = -x i := by
  simp [model, mulVec, dotProduct, entries, unit, apply_ite]

theorem upper_row (x : V → ℚ) (i : V) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inl i)) = x i := by
  simp [model, mulVec, dotProduct, entries, unit, apply_ite]

theorem edge_row (x : V → ℚ) (i j : V) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inr (i,j))) =
      if active G A i j then x i + x j else 0 := by
  by_cases h : active G A i j
  · simp only [model, mulVec, dotProduct, map_apply, of_apply, entries, ite_eq_left h,
      map_add, add_mul, sum_add_distrib]
    simp [unit, apply_ite]
  simp [model, mulVec, dotProduct, entries, h]

theorem feasible_iff (x : V → ℚ) :
    Feasible G A x ↔ (model G A w).A.map (Int.castRingHom ℚ) *ᵥ x ≤
      (fun i ↦ ((model G A w).b i : ℚ)) := by
  constructor
  · intro h
    rintro (i | i | ⟨i,j⟩)
    · rw [lower_row]
      simpa [model] using h.nonneg i
    · rw [upper_row]
      by_cases hi : i ∈ A
      · simpa [model, hi] using h.upper i
      simp [model, hi, h.outside i hi]
    · rw [edge_row]
      split
      · next e => simpa [model] using h.edge i e.1 j e.2.1 e.2.2
      simp [model]
  · intro h
    have nn (i : V) : 0 ≤ x i := by
      have lo := h (.inl i)
      rw [lower_row] at lo
      simpa [model] using lo
    have ub (i : V) : x i ≤ if i ∈ A then 1 else 0 := by
      have hi := h (.inr (.inl i))
      rw [upper_row] at hi
      simpa [model, apply_ite] using hi
    refine ⟨nn, fun i ↦ (ub i).trans ?_, ?_, ?_⟩
    · split <;> simp
    · intro i hi
      exact le_antisymm (by simpa [hi] using ub i) (nn i)
    · intro i hi j hj e
      have bd := h (.inr (.inr (i,j)))
      rw [edge_row, ite_eq_left (show active G A i j from ⟨hi,hj,e⟩)] at bd
      simpa [model] using bd

theorem validModel : ValidModel := by
  intro V _ G A w
  refine ⟨⟨⟨0, (feasible_iff _).mp ?_⟩, ?_⟩, ?_⟩
  · constructor <;> simp
  · intro x h
    have hz : x = 0 := by
      funext i
      have lo := h (.inl i)
      have hi := h (.inr (.inl i))
      rw [lower_row, Pi.zero_apply] at lo
      rw [upper_row, Pi.zero_apply] at hi
      exact le_antisymm hi (neg_nonpos.mp lo)
    rw [hz, dotProduct_zero]
  · rintro (i | i | ⟨i,j⟩) k <;>
      simp only [model, of_apply, entries, unit] <;> split_ifs <;> decide

end GroupOptimization.GeneralDeltaIP.Stable.Relax
