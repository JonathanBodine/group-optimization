import GeneralDeltaChallenges.Paper6Charts

/-! # Theorem 6.3. A private pivot chart with ordered terminal sites -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

def rval (a : Fin n → ℤ) : Fin n → ℚ := fun i ↦ (a i : ℚ)

def diff (u v : Fin 3 → V) (x : V → ℚ) (i : Fin 3) := x (u i) - x (v i)

/-- The rows on the physical coordinates agree up to the private row space
for each *fixed* assignment of site potentials. -/
def Replaces (T : Mat ℤ p n) (a b : Fin n → ℤ) (u v : Fin 3 → V) : Prop :=
  ∃ (k d : ℕ) (T' : Mat ℤ p n) (A : Mat ℤ d n) (e : Fin p ⊕ Fin k ≃ Fin n)
    (f : Fin (d+1) → V), d ≤ 2 ∧ Injective f ∧ Ready T' A e ∧
    ∀ (x : V → ℚ) (w : Fin n → ℚ),
      w - (diff u v x 0 • rval a + diff u v x 1 • rval b) ∈ Cap.rowSpace T ↔
      w - ((fun i : Fin d ↦ x (f i.castSucc) - x (f i.succ)) ᵥ* rat A) ∈ Cap.rowSpace T'

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
