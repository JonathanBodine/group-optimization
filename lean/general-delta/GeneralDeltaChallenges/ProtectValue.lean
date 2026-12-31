import GeneralDeltaChallenges.ClassSpan
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-! # Marks protecting a separately additive value on set lattices -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

/-- In each coordinate, sum the values obtained on singleton inputs. -/
def SeparateSum {I V K : Type} [DecidableEq I] [AddCommGroup K]
    (T : (I → Finset V) → K) : Prop :=
  ∀ X i, T X = ∑ v ∈ X i, T (Function.update X i {v})

/-- One mark per coordinate works simultaneously at every common cost
threshold and for every tuple of lattice members containing those marks. -/
def ProtectValue : Prop :=
  ∀ {I V K : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [AddCommGroup K]
    (D : I → Finset V) (L : I → Finset (Finset V)) (c : I → Finset V → ℚ)
    (T : (I → Finset V) → K),
    (∀ i, ∅ ∈ L i) → (∀ i, D i ∈ L i) → (∀ i, ∀ S ∈ L i, S ⊆ D i) →
    (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, A ∪ B ∈ L i) →
    (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, A ∩ B ∈ L i) →
    (∀ i, ∀ S ∈ L i, 0 ≤ c i S) →
    (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, c i (A ∪ B) + c i (A ∩ B) ≤ c i A + c i B) →
    SeparateSum T → T D ≠ 0 →
    ∃ m : I → V, (∀ i, m i ∈ D i) ∧
      ∀ (t : ℚ) (H : I → Finset V),
        (∀ i, c i ∅ ≤ t) → (∀ i, c i (D i) ≤ t) →
        (∀ i, H i ∈ L i) → (∀ i, c i (H i) ≤ t) → (∀ i, m i ∈ H i) →
        ∃ Z : I → Finset V, (∀ i, Z i ∈ L i ∧ Z i ⊆ H i ∧ c i (Z i) ≤ 3 * t) ∧ T Z ≠ 0

end GroupOptimization.GeneralDeltaIP.PolyHit
