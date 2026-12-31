import GeneralDeltaChallenges.MarkStop

/-! # Keeping the ranks during rounding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def Witness (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (a : ι) : Prop :=
  a ∉ X ∧ (∀ x ∈ B, (∀ j ∈ X, x j = 0) → x a = 0)

def ExactRound : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι) (X : Set ι) (k : ℕ), Frame B e →
    cutOrder B X = k → k < rk B X → k < rk B Xᶜ →
    (∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S) →
    ∃ T, Clean e univ T ∧ cutOrder B T = k ∧ rk B T = rk B X ∧ rk B Tᶜ = rk B Xᶜ ∧
      (Nat.card X ≤ Nat.card T ∨ ∃ a, Witness B T a) ∧
      (Nat.card ↥(Xᶜ : Set ι) ≤ Nat.card ↥(Tᶜ : Set ι) ∨ ∃ a, Witness B Tᶜ a)

def ShrinkLarge : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
    ThreeConnected B → cutOrder B X = 2 → 2 < rk B X → 4 ≤ Nat.card X →
      ∃ Q H, Q ⊆ X ∧ ¬ X ⊆ Q ∧ H ⊆ X \ Q ∧ Holds B X Q H 2 ∧
        Sums (center B H) Q (Q ∪ Xᶜ)

def ShrinkTriple : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
    ThreeConnected B → cutOrder B X = 2 → 2 < rk B X → Nat.card X = 3 →
    (∃ a, Witness B X a) →
      ∃ Q H, Q ⊆ X ∧ ¬ X ⊆ Q ∧ H ⊆ X \ Q ∧ Holds B X Q H 2 ∧
        Sums (center B H) Q (Q ∪ Xᶜ)

end GroupOptimization.GeneralDeltaIP.Mark
