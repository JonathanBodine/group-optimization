import GeneralDeltaChallenges.ScaleHit
import Mathlib.Algebra.Module.Pi
import GeneralDeltaChallenges.Paper5Lattices
import GeneralDeltaChallenges.ProtectValue
import Mathlib.LinearAlgebra.Span.Defs

/-! # Appendix P. Costs and reward thresholds over the reals. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

def Classes : Prop :=
  ∀ {V K : Type} [DecidableEq V] [Field K]
    (D : Finset V) (L : Finset (Finset V)) (c : Finset V → ℝ) (t : ℝ),
    ∅ ∈ L → D ∈ L → (∀ S ∈ L, S ⊆ D) →
    (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L) →
    (∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) →
    (∀ S ∈ L, 0 ≤ c S) →
    (∀ A ∈ L, ∀ B ∈ L, c (A ∪ B) + c (A ∩ B) ≤ c A + c B) →
    c ∅ ≤ t → c D ≤ t →
    let indicator := fun S : Finset V ↦ fun v : V ↦ if v ∈ S then (1 : K) else 0
    ∀ v ∈ D, indicator (D.filter fun x ↦ ∀ S ∈ L, c S ≤ t → (x ∈ S ↔ v ∈ S)) ∈
      Submodule.span K {y | ∃ S ∈ L, c S ≤ 2*t ∧ y = indicator S}

/-- Each slot is its own subset of a common universe, e.g. their disjoint union.
The multilinear form on indicators is given by its singleton expansions. -/
def Protect : Prop :=
  ∀ {I V K : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [AddCommGroup K]
    (D : I → Finset V) (L : I → Finset (Finset V)) (c : I → Finset V → ℝ)
    (T : (I → Finset V) → K),
    (∀ i, ∅ ∈ L i) → (∀ i, D i ∈ L i) → (∀ i, ∀ S ∈ L i, S ⊆ D i) →
    (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, A ∪ B ∈ L i) →
    (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, A ∩ B ∈ L i) →
    (∀ i, ∀ S ∈ L i, 0 ≤ c i S) →
    (∀ i, ∀ A ∈ L i, ∀ B ∈ L i, c i (A ∪ B) + c i (A ∩ B) ≤ c i A + c i B) →
    SeparateSum T → T D ≠ 0 →
    ∃ m : I → V, (∀ i, m i ∈ D i) ∧
      ∀ (t : ℝ) (H : I → Finset V),
        (∀ i, c i ∅ ≤ t) → (∀ i, c i (D i) ≤ t) →
        (∀ i, H i ∈ L i) → (∀ i, c i (H i) ≤ t) → (∀ i, m i ∈ H i) →
        ∃ Z : I → Finset V, (∀ i, Z i ∈ L i ∧ Z i ⊆ H i ∧ c i (Z i) ≤ 3 * t) ∧ T Z ≠ 0

def AtLeast {V : Type} (L : Finset (Finset V)) (F : Finset V → ℝ) (e : ℕ) :=
  ∀ Z : Finset V, Z.card < e → ∃ S ∈ L, Disjoint S Z ∧ 0 < F S

def LargeRewards : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℝ}
    {e t : ℕ} {M : ℝ}, RealReward L F → 1 ≤ e → 1 ≤ t →
    (∀ X : Finset V, AtLeast (delete L X) F e → ∃ S ∈ delete L X, M ≤ F S) →
    ∀ X' : Finset V, AtLeast L F (t*e + X'.card) → ∃ S ∈ delete L X', t*M ≤ F S

end GroupOptimization.GeneralDeltaIP.AstraWalks
