import GroupOptimization.DeltaModularIP.Shared.Brick.Hex
import GroupOptimization.DeltaModularIP.Shared.Compass.Route
import GroupOptimization.DeltaModularIP.Shared.DeviceClique.Limit

/-! # The pieces of a graphic quotient near an embedded wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

open PartialDevice Device

def free (t : E → C) (B : Set E) := {c | Disjoint (fiber t c) B}

structure Covered [Fintype E] [Fintype I] (U : Space I) (R : Space E) (i : E → I)
    (B : Set E) (h : ℕ) : Prop where
  embedding : Injective i
  minor : ∃ W, distance U W ≤ h ∧ HasMinor W R
  inside : ∀ S, Disjoint S B → Compass.Nearby U R i S h

structure Model {M : Type} [Fintype E] [Fintype M] (R L : Space E)
    (d : Link r → ℕ) (j : Steps d → E) (t : E → E) (s : M → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  polarity : Polarity R L
  small : ∀ c, cutOrder L (fiber t c) ≤ 2 ∧ Small (strands j) (allowance 10) (fiber t c)
  clean : QuotientDevice.Clean L t
  shows : QuotientDevice.Shows L t s f
  graphic : Clique.Graphical (L.map f)

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Producing a protected graph and reading a selected region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

open PartialDevice Device DeviceClique Compass

def size (g : ℕ → ℕ) (h : ℕ) := g (2+2*h)

def Supply [Fintype E] (R : Space E) (d : Link r → ℕ) (j : Steps d → E)
    (B : Set E) (a n : ℕ) :=
  ∃ (M : Type) (_ : Fintype M) (L : Space E) (t : E → E) (s : M → E)
    (f : Bits E →ₗ[ZMod 2] Bits M), Model R L d j t s f ∧ Lacks n (L.map f) ∧
      (∀ c ∈ free t B, (fiber t c).ncard ≤ a) ∧
      ∀ X ⊆ free t B, branchWidth (project L (t ⁻¹' X)) ≤
        a + 3 * branchWidth (project (L.map f) (s ⁻¹' X))

end GroupOptimization.DeltaModularIP.Shared.Brick

end
