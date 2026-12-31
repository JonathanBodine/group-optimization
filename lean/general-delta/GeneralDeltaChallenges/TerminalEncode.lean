import GeneralDeltaChallenges.TerminalAmbient

/-! # Changing from the relation presentation to the column presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def columns (m : Bits E →ₗ[ZMod 2] K) : Set K := Set.range fun e ↦ m (Pi.single e 1)

structure Encodes (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M)
    (m : Bits E →ₗ[ZMod 2] K) : Prop where
  mem : ∀ x, m x ∈ Q ↔ x ∈ A
  read : ∀ x ∈ A, t (m x) = f x
  ker : LinearMap.ker m = A ⊓ LinearMap.ker f

def TraceTransfer : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {E M : Type}
    [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (m : Bits E →ₗ[ZMod 2] K),
    Encodes A f Q t m → Pair.Mapping A f → Traces (columns m) Q t

def OrderTransfer : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {E M : Type}
    [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (m : Bits E →ₗ[ZMod 2] K),
    Encodes A f Q t m → ∀ {R : Type} [Fintype R] (g : Bits E →ₗ[ZMod 2] Bits R),
    LinearMap.ker g = A ⊓ LinearMap.ker f → Rigid A g → Strong (columns m) Q

def Encode : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    4 ≤ Fintype.card M → Pair.Mapping A f →
      ∃ (K : Type) (_ : AddCommGroup K) (_ : Module (ZMod 2) K) (_ : Fintype K)
        (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (m : Bits E →ₗ[ZMod 2] K),
        Public Q t ∧ Encodes A f Q t m

end GroupOptimization.GeneralDeltaIP.Terminal
