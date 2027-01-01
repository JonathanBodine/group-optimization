import GeneralDeltaChallenges.AstraDiskOperations
import GeneralDeltaChallenges.Paper3Boundary
import GeneralDeltaChallenges.Paper3Configurations
import GeneralDeltaChallenges.TransportSphere
import GeneralDeltaChallenges.ExteriorCost
import GeneralDeltaChallenges.LaminarConverse

/-! # The cylinder, repair transport, linked boundaries and configurations -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Block PairRepair Interpolation Exterior CyclicTest Paper.S3

/-- 9.8 in the finite primal–dual encoding. -/
def RootedCylinder : Prop := Angular.Tube ∧ Boundary.RootedGrid

/-- Both implications hold with the same constant, with the polarity
of the hypothesis determining the conclusion. -/
def CostConverse : Prop :=
  ∀ e : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
    (repair (dual (rim f)) e → editRows (derivative n ∘ f) univ k) ∧
    (repair (gaps (rim f) (cyclic n)) e → laminarCost f univ k)

/-- 9.9. The finite encoding uses dual incidence of the capped annulus,
and boundary adjacency and disjoint-path nonalternation for the disk.
The zero-padded form of the vertex relation on one shore is coeff. -/
def BoundaryTransport : Prop :=
  (EitherRepair ∧ CostConverse) ∧
  (Transport.AnnularTransfer ∧ Transport.MinorBounds) ∧
  (DiskJoin ∧ VertexJoin)

/-- D.53. The fan is allowed as a rooted minor and the annulus uses
primal–dual incidence. p = m+1, so the hypothesis on the nested cycles
is (d+3)(p+1), with d+1 vertices in the boundary list. -/
def LinkedBoundary : Prop :=
  ∀ k, ∃ e m : ℕ, 2 ≤ m ∧ 4*(m+1) ≤ e ∧
    (∀ {E M I V : Type} [Fintype E] [Fintype M] [Fintype I]
      (T : Relations.Rel E M) (a b : I → V) (u : M → V),
      translation T → freeInput T → Cylinder.graphTest T a b u k →
      Cylinder.linkedFan a b u → repair (dual T) e) ∧
    (∀ {E : Type} [Fintype E] {d : ℕ} (T : Relations.Rel E (Fin (d+1))),
      repair (dual T) (d+1)) ∧
    (∀ {E I V : Type} [Fintype E] [Fintype I] [Fintype V] {d : ℕ}
      (T : Relations.Rel E (Fin (d+1))) (a b : I → V) (u : Fin (d+1) → V),
      translation T → freeInput T → Cylinder.graphTest T a b u k →
      4*(m+1) ≤ d+1 → Boundary.Annulus a b u (m+1) → within T e)

/-- 9.10. Apex grids always yield an amalgam on the dual side. -/
def ConfigurationBound : Prop :=
  ∀ k : ℕ, ∃ n₀ b : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {E : Type} [Fintype E]
    (W : Relations.Space E) (S : Set E), Flag.nonregularity W ≤ k →
    (Paper.S3.Plane n W S →
      ∃ Z, Pair.Join Z S ∧ (distance (dual W) Z ≤ b ∨ distance W Z ≤ b)) ∧
    (Layered n W S → ∃ Z, Pair.Join Z S ∧ distance (dual W) Z ≤ b)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
