import GeneralDeltaChallenges.FabricRegular

/-! # Linear functionals and quotients of a binary triangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

def Pin : Prop :=
  ∀ (U : Submodule Bin Triple), (∀ v ∈ U, PortChart.even v) →
    ∀ t, PortChart.even t → (∀ i, (∀ v ∈ U, v i = 0) → t i = 0) → t ∈ U

def Read : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module Bin E] (g : E →ₗ[Bin] Triple)
    (f : E →ₗ[Bin] Bin), (∀ x, PortChart.even (g x)) →
    (∀ x, g x = 0 → f x = 0) →
    (∀ x, f x = 0) ∨ ∃ i, ∀ x, f x = g x i

def select (a : Fin 3 → Option (Fin 3)) (t : Triple) : Triple :=
  fun i ↦ ((a i).map t).getD 0

def Shrink : Prop :=
  ∀ (U : Submodule Bin Triple), (∀ v ∈ U, PortChart.even v) →
    ∃ a : Fin 3 → Option (Fin 3), ∀ t, PortChart.even t →
      PortChart.even (select a t) ∧ (select a t = 0 ↔ t ∈ U)

def Puncture : Prop :=
  ∀ {E : Type} [Fintype E] (U V : PortChart.Space E) (W : PortChart.Space (E ⊕ Fin 3)),
    U ≤ V → Regular W → (∀ w ∈ W, PortChart.even (w ∘ Sum.inr)) →
    (∀ z, z ∈ V ↔ ∃ t : Triple, Sum.elim z t ∈ W) →
    (∀ z, Sum.elim z (0 : Triple) ∈ W → z ∈ U) →
      PortChart.tagged U V

end GroupOptimization.GeneralDeltaIP.Fabric
