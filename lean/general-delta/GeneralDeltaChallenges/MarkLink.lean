import GeneralDeltaChallenges.MarkMinimal

/-! # Preserving the order of a boundary under a partial contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι : Type}

/-- Rank of a set of columns in the given labelled space. -/
def rk (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :=
  finrank (ZMod 2) (project B S)

/-- Keep Q on a shore X. The other shore remains untouched.
The pins H may be any subset of the discarded labels. -/
def Holds (B : Submodule (ZMod 2) (ι → ZMod 2)) (X Q H : Set ι) (k : ℕ) : Prop :=
  k + rk B H + rk B ((Q ∪ Xᶜ) ∪ H) ≤ rk B (Q ∪ H) + rk B (Xᶜ ∪ H)

def Link : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X Q : Set ι) (k : ℕ),
    Q ⊆ X → (∀ S, Q ⊆ S → S ⊆ X → k ≤ cutOrder B S) →
      ∃ H ⊆ X \ Q, Holds B X Q H k

def ExteriorOrder : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X Q H S : Set ι),
    Q ⊆ X → H ⊆ X \ Q → Holds B X Q H (cutOrder B X) → S ⊆ Xᶜ →
      cutOrder B S ≤ cutOrder (project (center B H) (Q ∪ Xᶜ))
        (Subtype.val ⁻¹' S)

end GroupOptimization.GeneralDeltaIP.Mark
