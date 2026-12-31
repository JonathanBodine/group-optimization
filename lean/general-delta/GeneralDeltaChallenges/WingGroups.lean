import GeneralDeltaChallenges.WingBoundary
import GeneralDeltaChallenges.BlockBits

/-! # Concentrating designated wings by a maximal free family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {C : Type} [Fintype C]

/-- Conditions on the cuts that respect a partition into small blocks
of order at most two. L is an inclusive order budget. -/
structure Family (r : Finset C → ℕ) (P : Finset C → Prop) (L : ℕ) : Prop where
  empty : r ∅ = 0
  comp : ∀ S, r Sᶜ = r S
  submod : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T
  orient : ∀ S, r S ≤ L → (P S ↔ ¬ P Sᶜ)
  bot : P ∅
  single : ∀ i, r {i} ≤ 2 ∧ P {i}
  down : ∀ S T, r S ≤ L → P S → T ⊆ S → r T ≤ L → P T
  join : ∀ S T, r S ≤ L → P S → r T ≤ L → P T → r (S ∪ T) ≤ L → P (S ∪ T)

def Linked (r : Finset C → ℕ) (T : Finset C) : Prop :=
  ∀ S, 2 * min (T ∩ S).card (T \ S).card ≤ r S

/-- A small union Y together with disjoint groups outside Y. Each
group raises the order of Y by exactly one. -/
structure Groups (r : Finset C → ℕ) (P : Finset C → Prop)
    (M Y : Finset C) (F : Finset (Finset C)) : Prop where
  small : P Y
  separate : ∀ A ∈ F, Disjoint Y A
  disjoint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  tight : ∀ A ∈ F, P (Y ∪ A) ∧ r (Y ∪ A) = r Y + 1
  cover : ∀ c ∈ M, c ∉ Y → ∃ A ∈ F, c ∈ A

def Concentrate : Prop :=
  ∀ {C : Type} [Fintype C] (r : Finset C → ℕ) (P : Finset C → Prop)
    (M : Finset C) (n L : ℕ), 1 ≤ n → 4 * n ≤ L → Family r P L →
      (∃ T : Finset C, T ⊆ M ∧ T.card = n ∧ Linked r T) ∨
      ∃ Y F, r Y < 2 * n ∧ Groups r P M Y F

def order {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)
    (S : Finset C) := cutOrder U (region p S)

def FamilyOfBlocks : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (L : ℕ),
    Flag.Tangle B L P → Partition B P 2 p →
    Family (order B p) (fun S ↦ P (region p S)) L

/-- The marked-block assertion needed by order-two restoration. -/
def MarkBound : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ, ∀ {ι C : Type} [Fintype ι] [Fintype C]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
    (p : ι → C) (I : Set ι) (M : Finset C),
      ThreeConnected B → Flag.nonregularity B ≤ k → System B P p I →
      regularDistance (center B I) ≤ a →
      (∀ c ∈ M, BadWing B (fiber p c)) → Linked (order B p) M → M.card ≤ b

end GroupOptimization.GeneralDeltaIP.Wing
