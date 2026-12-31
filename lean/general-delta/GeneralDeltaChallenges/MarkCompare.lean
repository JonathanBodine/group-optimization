import GeneralDeltaChallenges.Mark

/-! # Deleting duplicate readings before a regular comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

/-- The target positions in the projected space must still refer to the
original coordinates. No other position of their wing remains. -/
def Compression (p : ι → C) (M : Finset C) (X : Set ι)
    (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X) : Prop :=
  (∀ c j, (r c j).val = e c j) ∧
    (∀ i, i ∈ X ↔ p i ∉ M ∨ ∃ c j, i = e c j)

def Compress : Prop :=
  ∀ {ι C : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (M : Finset C) (e : ↥M → Fin 3 → ι),
    (∀ c : ↥M, ReadsAll V (fiber p c.val) (e c)) → Links V e univ 0 →
    ∃ (X : Set ι) (r : ↥M → Fin 3 → ↥X), Compression p M X e r ∧
      Separated r univ ∧ (∀ c, Triangle (project V X) (r c)) ∧ Links (project V X) r univ 0

def Repair : Prop :=
  ∀ {ι C : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι) (M : Finset C) (a : ℕ),
    regularDistance V ≤ a → (∀ c ∈ M, SumLaw V (e c)) → Links V e M 0 →
    ∃ R, Regular R ∧ distance V R ≤ 4 * a ∧
      (∀ c ∈ M, SumLaw R (e c)) ∧ Links R e M (8 * a)

end GroupOptimization.GeneralDeltaIP.Mark
