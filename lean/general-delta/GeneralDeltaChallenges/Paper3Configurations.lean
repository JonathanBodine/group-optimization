import GeneralDeltaChallenges.TiersLayers
import GeneralDeltaChallenges.TerraceLayered

/-!
# Theorem 3.25 — pair joins for the two reading configurations
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


open Scenery

/-- A combinatorial disk with ordered rim contacts and n separating cycles.
The disk is represented by its primal and dual incidence maps, including the
rim gaps, via `Faces.Witness`. The last page in the stack is the input cycle.
The cycle edges belong to the inside. No drawing coordinates are used. -/
def Plane {E : Type} [Fintype E] (n : ℕ) (W : Relations.Space E) (S : Set E) : Prop :=
  ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (d m : ℕ) (G : Scene E V)
    (p : Fin (d+1) → V) (c d' : E → F) (q : Fin (d+1) → F) (R A : ℕ → Set V)
    (y : Fin (m+1) → V) (e : Fin (m+1) → E) (t : Bits F),
    W = total G ∧ G.rim ⊆ Set.range p ∧ Injective p ∧
    Faces.Witness G.a G.b G.graph p c d' q ∧
    Tiers.Stack G.a G.b G.graph p c d' q R A n ∧
    Set.range y = R (n+1) ∧ Carve.Page G.a G.b G.graph p c d' q y e t (A (n+1)) ∧
    S = Tiers.inside c d' G.graph t e

/-- The ordinary levels and the apex, with a rooted inside grid model
and disjoint paths from level 2n. The grid parameter is its side minus
one, so the top row and the path family both have size n. -/
def Layered {E : Type} [Fintype E] (n : ℕ) (W : Relations.Space E) (S : Set E) : Prop :=
  ∃ m, n = m+1 ∧ Terrace.Placed W S m

/-- Theorem 3.25. Both alternatives have the same size and distance bounds. -/
def PlaneOrLayered : Prop :=
  ∀ k : ℕ, ∃ n₀ b : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {E : Type} [Fintype E]
    (W : Relations.Space E) (S : Set E), (Plane n W S ∨ Layered n W S) →
    nonregularity W ≤ k →
    ∃ Z, Pair.Join Z S ∧ (distance (dual W) Z ≤ b ∨ distance W Z ≤ b)

end GroupOptimization.GeneralDeltaIP.Paper.S3
