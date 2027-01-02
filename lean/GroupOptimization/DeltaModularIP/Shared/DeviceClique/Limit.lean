import GroupOptimization.DeltaModularIP.Shared.Device.SplitImage
import GroupOptimization.DeltaModularIP.Shared.Perimeter.Ends

/-! # Tracing a minor through disjoint star replacements -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

def Survivor (U : Space E) (q : I → E) (P : Set E) (R : Space I) :=
  Injective q ∧ Disjoint (Set.range q) P ∧ copies (center U P) q = R

def Thin (q : I → E) (e : Fin 3 → E) := (q ⁻¹' Set.range e).Subsingleton

def Active (R : Space I) := ∀ i, ∃ z ∈ R, z i ≠ 0

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

end

/-! # Excluding cliques through bounded edits and simultaneous devices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

def Lacks [Fintype E] (p : ℕ) (U : Space E) :=
  ¬ HasMinor U (gradient p) ∧ ¬ HasMinor (dual U) (gradient p)

end GroupOptimization.DeltaModularIP.Shared.DeviceClique

end
