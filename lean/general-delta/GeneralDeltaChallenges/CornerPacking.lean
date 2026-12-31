import GeneralDeltaChallenges.CutPacking

/-! # Cographic transfers as cyclic differences of three bits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset
open scoped Classical

namespace Corner

variable {V I G : Type} [DecidableEq V] [AddCommGroup G] [Fintype I]

def delta (x : Fin 3 → ℤ) : Transfer := fun j ↦ x (j-1) - x j

def bits (c : Fin 3 → V) (X : Finset V) : Fin 3 → ℤ := fun j ↦ if c j ∈ X then 1 else 0

def trace (c : Fin 3 → V) (X : Finset V) : Transfer := delta (bits c X)

def Rule (T : I → TransferTable G) (c : I → Fin 3 → V) (q : ℕ) : Prop :=
  ∀ (x : V → ℤ) (a : I → Tag G),
    (∀ i, (T i).Request q (delta (x ∘ c i)) (a i)) →
    (∑ i, (a i).1) = 0 → (∑ i, (a i).2) = 0

end Corner

def CornerPacking : Prop :=
  ∀ q L : ℕ, ∃ b : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (T : I → TransferTable G) (c : I → Fin 3 → V), Corner.Rule T c q →
    ∀ {H : Type} [Fintype H] (S : H → Finset V) (a : H → I → Tag G) (w : H → ℝ),
      (∀ h i, (T i).allow (Corner.trace (c i) (S h)) (a h i)) →
      (∀ h, (∑ i, (a h i).2) ≠ 0) → (∀ h, 0 ≤ w h) →
      (∀ i, (∑ h, if Corner.trace (c i) (S h) ∈ (T i).high then 0 else w h) ≤ (L : ℝ)) →
      (∑ h, w h) ≤ (b : ℝ)

def CornerReduction : Prop := CornerPacking → CographicTables

def CutReduction : Prop := CutPacking → CornerPacking

end GroupOptimization.GeneralDeltaIP.Packing
