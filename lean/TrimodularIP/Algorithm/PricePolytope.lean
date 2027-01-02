import TrimodularIP.Algorithm.PackingPrices
import TrimodularIP.Algorithm.Display

/-!
# Explicit and hidden polytopes for the inner search
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Margin
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n T : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {z : Fin n → ℝ} {c : ι → ℝ}

def priceDisplay (x : ι → ℚ) (T : ℕ) : Display ι (Option (ι ⊕ ι)) ι where
  A := Matrix.of fun j ↦ match j with
    | none => x
    | some (.inl i) => -Pi.single i 1
    | some (.inr i) => Pi.single i 1
  b := fun j ↦ match j with
    | none => T
    | some (.inl _) => 0
    | some (.inr _) => 1
  coord := id

theorem priceDisplay_iff (x : ι → ℚ) :
    c ∈ (priceDisplay x T).feasible ↔
      0 ≤ c ∧ (∀ i, c i ≤ 1) ∧ c ⬝ᵥ toReal x ≤ (T : ℝ) := by
  let P := priceDisplay x T
  have lo (i : ι) : (realMatrix P.A *ᵥ c) (some (.inl i)) = -c i := by
    simp [mulVec,dotProduct,realMatrix,P,priceDisplay,Pi.single_apply,apply_ite Rat.cast,ite_mul]
  have hi (i : ι) : (realMatrix P.A *ᵥ c) (some (.inr i)) = c i := by
    simp [mulVec,dotProduct,realMatrix,P,priceDisplay,Pi.single_apply,apply_ite Rat.cast,ite_mul]
  have cost : (realMatrix P.A *ᵥ c) none = c ⬝ᵥ toReal x := dotProduct_comm _ _
  have aux : c ∈ P.feasible ↔ realMatrix P.A *ᵥ c ≤ toReal P.b := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun hy ↦ ⟨c,hy,rfl⟩
  rw [aux]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_,fun i ↦ ?_,?_⟩
    · have hh := h (some (.inl i))
      rw [lo] at hh
      simpa [P,toReal,priceDisplay] using hh
    · have hh := h (some (.inr i))
      rw [hi] at hh
      simpa [P,toReal,priceDisplay] using hh
    · rw [← cost]
      simpa [P,toReal,priceDisplay] using h none
  · rintro ⟨hl,hh,hcost⟩ (_|i)
    · rw [cost]
      simpa [P,toReal,priceDisplay] using hcost
    rcases i with i|i
    · rw [lo]
      simpa [P,toReal,priceDisplay] using hl i
    · rw [hi]
      simpa [P,toReal,priceDisplay] using hh i

end GroupOptimization.TrimodularIP
