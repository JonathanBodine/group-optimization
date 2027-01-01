import GeneralDeltaChallenges.Paper6Shore

/-! # Lemmas M.3 and M.4. Minimum cost per flipped coordinate -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP Paper.S6.Shore
open GroupSFM GroupSFM.Machine
open scoped Classical

variable {n m : ℕ}

def flip (x z : Fin m → ℤ) (i : Fin m) := if x i = 0 then z i else 1 - z i

/-- The comparison uses cross multiplication. A binary change has 1-norm
equal to the sum of its coordinates, and the zero change is harmless. -/
def Steep (f : Fin m → Dart (Fin n)) (c x z : Fin m → ℤ) : Prop :=
  bits z ∧ flux (turn f x) z = 0 ∧ cost c x ⬝ᵥ z < 0 ∧
    ∀ u, bits u → flux (turn f x) u = 0 →
      gain u * (cost c x ⬝ᵥ z) ≤ gain z * (cost c x ⬝ᵥ u)

/-- A single ternary LP, using lexicographic perturbation of its integer cost.
The feasible demand b is determined by the given x. -/
def Improvement : Prop :=
  ∀ {n m : ℕ} (f : Fin m → Dart (Fin n)) (c x : Fin m → ℤ), bits x →
    let P := model (turn f x) (Stable.Box.tilt m (cost c x)) true
    P.Ok ∧ P.Small 1 ∧ ∀ Z, P.Cert Z →
      let z : Fin m → ℤ := fun i ↦ if rate Z.x < 0 ∧ 0 < usage Z.y i then 1 else 0
      (0 ≤ cost c x ⬝ᵥ z ∧
        ∀ y, bits y → flux f y = flux f x → c ⬝ᵥ x ≤ c ⬝ᵥ y) ∨
      (Steep f c x z ∧ bits (flip x z) ∧ flux f (flip x z) = flux f x ∧
        c ⬝ᵥ flip x z = c ⬝ᵥ x + cost c x ⬝ᵥ z)

/-- Applies to every prefix of strict steps, including any choice among ties. -/
def ImprovementCount : Prop :=
  ∀ {n m : ℕ} (f : Fin m → Dart (Fin n)) (c : Fin m → ℤ)
    (y : ℕ → Fin m → ℤ) (t : ℕ), bits (y 0) →
    (∀ i, i < t → ∃ z, Steep f c (y i) z ∧ y (i+1) = flip (y i) z) →
      (m ≤ 1 → t ≤ 1) ∧ (2 ≤ m → t < 2*m^3*(m+1))

end GroupOptimization.GeneralDeltaIP.AstraWalks
