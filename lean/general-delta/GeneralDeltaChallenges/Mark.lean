import GeneralDeltaChallenges.WingGroups

/-! # Triangles in a center and cuts through the original labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def votes (e : Fin 3 → ι) (S : Set ι) : Prop :=
  (e 0 ∈ S ∧ e 1 ∈ S) ∨ (e 0 ∈ S ∧ e 2 ∈ S) ∨ (e 1 ∈ S ∧ e 2 ∈ S)

def side (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) :=
  M.filter fun c ↦ votes (e c) S

def Separated (e : C → Fin 3 → ι) (M : Finset C) : Prop :=
  ∀ c ∈ M, ∀ d ∈ M, c ≠ d → ∀ i j, e c i ≠ e d j

def SumLaw (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : Fin 3 → ι) : Prop :=
  ∀ x ∈ B, x (e 2) = x (e 0) + x (e 1)

def Clean (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) : Prop :=
  ∀ c ∈ M, ∀ i, e c i ∈ S ↔ votes (e c) S

def Links (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (M : Finset C) (u : ℕ) : Prop :=
  ∀ S, 2 * min (side e M S).card (side e M Sᶜ).card ≤ cutOrder B S + u

def ReadsAll (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (e : Fin 3 → ι) : Prop :=
  (∀ i, e i ∈ D) ∧ Triangle B e ∧
    ∀ x ∈ B, (∀ i, x (e i) = 0) → ∀ j ∈ D, x j = 0

def Represent : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (I : Set ι) (M : Finset C),
    ThreeConnected B → System B P p I → (∀ c ∈ M, BadWing B (fiber p c)) →
      ∃ e : ↥M → Fin 3 → ι, Separated e univ ∧
        ∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)

def Transfer : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (P : Set ι → Prop) (p : ι → C) (I : Set ι) (M : Finset C) (e : ↥M → Fin 3 → ι),
    System B P p I → Linked (order B p) M →
    (∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)) →
      Links (center B I) e univ 0

def Round : Prop :=
  ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι), Separated e M →
    (∀ c ∈ M, SumLaw B (e c)) → ∃ T, Clean e M T ∧ side e M T = side e M S ∧
      cutOrder B T ≤ cutOrder B S

def Thin : Prop :=
  ∀ u l : ℕ, ∃ b : ℕ, ∀ {ι C : Type} [Fintype ι]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) (M : Finset C),
    b ≤ M.card → Separated e M → (∀ c ∈ M, SumLaw B (e c)) → Links B e M u →
      ∃ L ⊆ M, L.card = l ∧ Links B e L 0

end GroupOptimization.GeneralDeltaIP.Mark
