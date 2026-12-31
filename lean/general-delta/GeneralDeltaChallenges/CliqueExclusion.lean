import GeneralDeltaChallenges.CliqueArms

/-! # Excluding the signed obstruction in each coordinate of the display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M E : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {σ : E → Bits M} {F : E → Set M} {w : E → Bits M} {r : E → M}

def offer (σ : E → Bits M) (F : E → Set M) (i : E) (x : M) (b : ZMod 2) :=
  b = σ i x ∨ x ∈ F i

structure ScalarSystem [Fintype M] (A : Space E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (β : Fin k) (σ : E → Bits M) (F : E → Set M) : Prop where
  inside : ∀ i, F i ⊆ boundary A tag f i
  exactBits : ∀ i, ∀ u ∈ boundary A tag f i, ∀ v ∈ boundary A tag f i, u ≠ v → ∀ b,
    Carries (privateSpace A tag i) f ((LinearMap.proj β).comp g) u v b ↔
      b = σ i u + σ i v ∨ u ∈ F i ∨ v ∈ F i
  fixed : ∀ i, (boundary A tag f i).Nonempty → F i = ∅ →
    ∀ x ∈ privateSpace A tag i, g x β = f x ⬝ᵥ σ i

def ScalarSystems : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
    (U A W : Space E) (Q : Set E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
    SplitDisplay U Q l tag A W f g →
    ∀ β : Fin k, ∃ σ F, ScalarSystem A tag f g β σ F

def ArmLists : Prop :=
  ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ}
    (U A W : Space E) (Q : Set E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (β : Fin k) (σ : E → Bits M) (F : E → Set M) (w : E → Bits M) (r : E → M),
    SplitDisplay U Q l tag A W f g → ScalarSystem A tag f g β σ F →
    Allowed (boundary A tag f) (offer σ F) w → RootChoice (boundary A tag f) r →
    ∃ (J : Fin 3 → Set E) (h : Fin 3 → Wire (boundary A tag f) r → Bits (Fin k)),
      (∀ t, GraphList (center U (J t)) Wire.source Wire.target (h t)) ∧
      ∀ e, ∑ t, h t e β = Wire.bit w e

def Exclusion : Prop :=
  ∀ D k : ℕ, 2 ≤ D → ∃ s : ℕ, 1 ≤ s ∧
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
      (U A W : Space E) (Q : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (β : Fin k) (σ : E → Bits M) (F : E → Set M),
    WithCap D U → SplitDisplay U Q l tag A W f g → ScalarSystem A tag f g β σ F →
    ¬ Extra (arms (boundary A tag f) (offer σ F)) s

end GroupOptimization.GeneralDeltaIP.Clique
