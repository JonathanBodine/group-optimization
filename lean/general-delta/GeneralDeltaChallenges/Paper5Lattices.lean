import GeneralDeltaChallenges.CubeDegree
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Lattice.Basic

/-! # Section 5.2. Transversals on a finite union- and intersection-closed family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V : Type} [DecidableEq V]

structure RealReward (L : Finset (Finset V)) (F : Finset V → ℝ) : Prop where
  empty : ∅ ∈ L
  union : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∪ Y ∈ L
  inter : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∩ Y ∈ L
  zero : F ∅ = 0
  sup : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → F X + F Y ≤ F (X ∩ Y) + F (X ∪ Y)

def Transversal (L : Finset (Finset V)) (F : Finset V → ℝ) (b : ℕ) :=
  ∃ P : Finset V, P.card ≤ b ∧ ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty

/-- Theorem 5.7. Degrees are arbitrary individual bounds. -/
def PrimeTransversal : Prop :=
  ∀ (r : ℕ) (q d : Fin r → ℕ), 1 ≤ r → (∀ i, (q i).Prime) → Function.Injective q →
    ∃ b : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (L : Finset (Finset V)) (F : Finset V → ℝ) (f : (i : Fin r) → Finset V → ZMod (q i)),
      RealReward L F → (∀ i, Degree (d i) (f i) ∧ f i ∅ ≠ 0) →
      (∀ X ∈ L, 0 < F X → ∃ i, f i X = 0) → Transversal L F b

end GroupOptimization.GeneralDeltaIP.Paper.S5
