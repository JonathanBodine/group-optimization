import GeneralDeltaChallenges.BlockBits

/-! # Detaching a disjoint family of bad blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def Replaced (p : ι → C) (H L : Finset C) (V : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ x, x ∈ V ↔
    restrictCoords (ZMod 2) (region p (H ∪ L))ᶜ x ∈ project U (region p (H ∪ L))ᶜ ∧
    (∀ c ∈ H, restrictCoords (ZMod 2) (fiber p c) x ∈ sectionSpace U (fiber p c)) ∧
    (∀ c ∈ L, restrictCoords (ZMod 2) (fiber p c) x ∈ project U (fiber p c))

def Replace : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (H L : Finset C) (q : ℕ), Disjoint H L → Sides B p H L q →
    (∀ c ∈ H, Regular (sectionSpace B (fiber p c))) →
    (∀ c ∈ L, Regular (project B (fiber p c))) →
    ∃ V, Replaced B p H L V ∧ distance B V ≤ 2 * q ∧
      regularDistance V ≤ regularDistance (project B (region p (H ∪ L))ᶜ)

def FreeBound : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C), Free B p T → (∀ c ∈ T, Bad B (fiber p c)) →
      T.card ≤ 2 ^ (Flag.nonregularity B + 1)

def Detach : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C), (∀ c ∈ T, Bad B (fiber p c) ∧ Flag.Small B (fiber p c)) →
    ∃ H L : Finset C, ∃ V, Disjoint H L ∧ H ∪ L = T ∧ Replaced B p H L V ∧
      distance B V ≤ 2 * 2 ^ (Flag.nonregularity B + 1) ∧
      regularDistance V ≤ regularDistance (project B (region p T)ᶜ)

end GroupOptimization.GeneralDeltaIP.Block
