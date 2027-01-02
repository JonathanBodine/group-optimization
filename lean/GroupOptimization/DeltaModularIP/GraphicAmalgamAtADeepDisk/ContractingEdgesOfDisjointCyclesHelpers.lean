import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.GluingDisksHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

section

local notation "ιₚ" => ((↑) : Plane → Sphere)
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

/-! ### Contraction in a segment neighborhood -/

def contractingEdgesOfDisjointCycles_aux_slide (r y x : ℝ) :=
  max x (min (min (x + 1 + r*x) (x + 1 - 2*(r*|y|)))
    (1 + (r*|y|)*(x-1-1/2)))

local notation "σ₀" => contractingEdgesOfDisjointCycles_aux_slide
open Filter

def contractingEdgesOfDisjointCycles_aux_move (g : Plane ≃ᵃ[ℝ] Plane)
    (r : ℝ) (z : Plane) : Plane := g.symm (σ₀ r (g z).2 (g z).1,(g z).2)

local notation "μ₀" => contractingEdgesOfDisjointCycles_aux_move

inductive contractingEdgesOfDisjointCycles_aux_flat : Set Sphere → Prop
  | empty : contractingEdgesOfDisjointCycles_aux_flat ∅
  | line (a b : Plane) : contractingEdgesOfDisjointCycles_aux_flat (straight a b)
  | union {S T : Set Sphere} :
      contractingEdgesOfDisjointCycles_aux_flat S → contractingEdgesOfDisjointCycles_aux_flat T →
      contractingEdgesOfDisjointCycles_aux_flat (S ∪ T)

local notation "Flat" => contractingEdgesOfDisjointCycles_aux_flat

structure contractingEdgesOfDisjointCycles_aux_shrink
    (A N : Set Sphere) (q : Sphere) (f : Sphere → Sphere) : Prop where
  cont : Continuous f
  onto : Surjective f
  fix : ∀ z ∉ N, f z = z
  collapse : ∀ z ∈ A, f z = q
  fibers : ∀ z w, f z = f w → z = w ∨ z ∈ A ∧ w ∈ A

local notation "Shrink" => contractingEdgesOfDisjointCycles_aux_shrink

def contractingEdgesOfDisjointCycles_aux_sweep (A : Set Sphere) (p q : Sphere) : Prop :=
  p ≠ q ∧ p ∈ A ∧ q ∈ A ∧ Flat A ∧
    ∀ N : Set Sphere, A ⊆ interior N → ∀ M : Set (Set Sphere), M.Finite →
      (∀ K ∈ M, Flat K ∧ A ∩ K ⊆ {p,q}) →
      ∃ f, Shrink A N q f ∧ ∀ K ∈ M, Flat (f '' K) ∧ (p ∉ K → ∀ z ∈ K, f z = z)

local notation "Sweep" => contractingEdgesOfDisjointCycles_aux_sweep
local notation "Ω" => PlaneWall.Sphere
local notation "ϕ" => testsAtLinkedBoundary_aux_sphere
local notation "π₀" => gluingDisks_aux_point

theorem contractingEdgesOfDisjointCycles_aux_step (C : Γ.Cycle) (i : Fin C.length) :
    (Γ.left (C.edge i) = C.vertex i ∧ Γ.right (C.edge i) = C.vertex (finRotate C.length i)) ∨
    (Γ.left (C.edge i) = C.vertex (finRotate C.length i) ∧ Γ.right (C.edge i) = C.vertex i) :=
  C.follows i

end
end GroupOptimization.DeltaModularIP.DiskAmalgam
end
