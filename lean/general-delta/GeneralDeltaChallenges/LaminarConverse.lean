import GeneralDeltaChallenges.LaminarStair
import GeneralDeltaChallenges.InterpolationCyclic

/-! # Converse bounds for all coordinate tables of a repaired system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

open Interpolation

def OnRows : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    laminarCost (fun i : D ↦ f i.val) Set.univ k ↔ laminarCost f D k

def BasisPins : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Space J)
    (H : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (v : J → Bits J) (e : ℕ),
    IdentityRows W D v → (∀ A, closePairs (parity ((center W A).map H)) e) →
    nearPins (fun i : D ↦ H (v i.val)) e

def GapConverse : Prop :=
  ∀ e : ℕ, ∃ k : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M]
    (Q : Relations.Rel E M) (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (d δ : Bits M →ₗ[ZMod 2] Bits M), Coordinates Q W H d δ →
    repair (gaps Q d) e → ∀ D, chart W D → forest W H D k

def VertexConverse : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
    (e : ℕ), Coordinates Q W H d δ →
    repair (dual Q) e → ∀ D, chart W D → low W (δ.comp H) D (12*e)

def Converse : Prop :=
  ∀ e : ℕ, ∃ k : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M]
    (Q : Relations.Rel E M) (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (d δ : Bits M →ₗ[ZMod 2] Bits M), Coordinates Q W H d δ →
    (repair (dual Q) e → ∀ D, chart W D → low W (δ.comp H) D k) ∧
    (repair (gaps Q d) e → ∀ D, chart W D → forest W H D k)

end GroupOptimization.GeneralDeltaIP.Laminar
