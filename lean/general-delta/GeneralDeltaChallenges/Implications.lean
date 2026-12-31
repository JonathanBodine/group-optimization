import GeneralDeltaChallenges.OddWalks

/-! # Signed motions on the changed positions of a half-integral solution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Motion

structure Rules (V : Type) where
  changed : Finset V
  arrow : V → V → Prop
  conflict : V → V → Prop
  symm : ∀ {i j}, conflict i j → conflict j i
  ends : ∀ {i j}, arrow i j ∨ conflict i j → i ∈ changed ∧ j ∈ changed

variable {V : Type} (R : Rules V)

def forward (S : Finset V) := S ⊆ R.changed ∧ ∀ i j, R.arrow i j → i ∈ S → j ∈ S

def safe (S : Finset V) := forward R S ∧ ∀ i j, R.conflict i j → i ∈ S → j ∉ S

def backward (S : Finset V) := S ⊆ R.changed ∧ ∀ i j, R.arrow i j → j ∈ S → i ∈ S

def pair (P N : Finset V) := forward R P ∧ backward R N ∧
  ∀ i j, R.conflict i j → i ∈ P → j ∈ N

def permits (v : V → ℚ) := (∀ i, i ∉ R.changed → v i = 0) ∧
  (∀ i j, R.arrow i j → v i ≤ v j) ∧ (∀ i j, R.conflict i j → v i + v j ≤ 0)

def Controls : Prop :=
  ∀ {V H : Type} [Fintype V] [AddCommGroup H] [Fintype H] (R : Rules V) (a : V → ℤ)
    (l : V → H), (∀ N, backward R N → 0 ≤ ∑ i ∈ N, a i) →
    (∀ S, safe R S → ∑ i ∈ S, l i = 0 → ∑ i ∈ S, a i ≤ 0) →
    ∃ T : Finset V, T ⊆ R.changed ∧ T.card ≤ 12 * (Fintype.card H - 1) ∧
      ∀ P N, pair R P N → Disjoint P T → ∑ i ∈ P, a i ≤ ∑ i ∈ N, a i

def Thresholds : Prop :=
  ∀ {V : Type} [Fintype V] (R : Rules V) (a : V → ℤ) (T : Finset V),
    (∀ P N, pair R P N → Disjoint P T → ∑ i ∈ P, a i ≤ ∑ i ∈ N, a i) →
    ∀ v, permits R v → (∀ i ∈ T, v i ≤ 0) → ∑ i, (a i : ℚ) * v i ≤ 0

end Motion

end GroupOptimization.GeneralDeltaIP.Stable
