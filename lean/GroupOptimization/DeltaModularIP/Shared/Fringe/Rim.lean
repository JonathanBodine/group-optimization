import GroupOptimization.DeltaModularIP.Shared.Compass.Route

/-! # Protecting a projection by changing the full space by at most one dimension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

def Protected (U : Space E) (S B : Set E) :=
  ∀ x ∈ U, (∀ j ∈ B, x j = 0) → S.indicator x ∈ U

end GroupOptimization.DeltaModularIP.Shared.Fringe

end

/-! # A single common potential for all shared vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

def roomLabels (q : F → H) (M : Set H) (L : Set E) : Set (F ⊕ E) :=
  Sum.inl '' (q ⁻¹' M) ∪ Sum.inr '' L

structure Rim (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (M : Set H) (L B : Set E) (N : Set V) (c : V) : Prop where
  subset : B ⊆ L
  edge : ∀ e ∈ L, a e ∈ N ∧ z e ∈ N
  inner : ∀ h ∈ M, ∀ v, v ≠ o → meets T q h v → v ∈ N
  outer : ∀ u : Bits V, (∀ e ∈ B, diff (ZMod 2) a z u e = 0) →
    (∀ e ∉ L, (a e ∈ N → u (a e) = u c) ∧ (z e ∈ N → u (z e) = u c)) ∧
    ∀ h ∉ M, ∀ v ∈ N, v ≠ o → meets T q h v → u v = u c

end GroupOptimization.DeltaModularIP.Shared.Fringe

end
