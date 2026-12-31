import GeneralDeltaChallenges.BrickModel
import GeneralDeltaChallenges.BlockWidthRestrict

/-! # Producing a protected graph and reading a selected region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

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

def Produce : Prop :=
  ∀ p h, 3 ≤ p → ∃ n, ∀ {I E : Type} [Fintype I] [Fintype E]
    (U : Space I) (R : Space E) (i : E → I) (B : Set E)
    (r : ℕ) (d : Link r → ℕ) (j : Steps d → E) (g : ℕ → ℕ),
    Covered U R i B h → Lacks p U → Monotone g → Minimum.Controlled U g →
    height 10 ≤ r → allowance 10 + size g h < (r-1)*(r-1) → Regular R → Injective j →
    copies R j = paths (ZMod 2) (lo r) (hi r) d → Supply R d j B (size g h) n

def Take : Prop :=
  ∀ Q : Geometry, ∀ {I E M : Type} [Fintype I] [Fintype E] [Fintype M]
    (U : Space I) (R L : Space E) (i : E → I) (B : Set E) (h b w : ℕ)
    (r : ℕ) (d : Link r → ℕ) (j : Steps d → E)
    (t : E → E) (s : M → E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Covered U R i B h → Model R L d j t s f →
    ∀ X ⊆ free t B, Selected (@Q) (L.map f) (s ⁻¹' X) b w →
      Found (@Q) U (max h b) w

end GroupOptimization.GeneralDeltaIP.Brick
