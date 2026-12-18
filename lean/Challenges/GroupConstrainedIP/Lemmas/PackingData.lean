module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.NetworkData

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Toll

open GainGraphs Finset
open scoped Classical

section

variable {V E G : Type*}

/-- Equation (8.1) of Theorem 8.1. Each occurrence of arc e has length cₑ/a + y_head(e). -/
def arcLength (D : GainMultidigraph V E G) (c : E → ℚ) (a : ℚ) (y : V → ℚ) (e : E) :=
  c e / a + y (D.head e)

variable [Fintype V]

/-- In Theorem 8.1 the nonnegative lengths sum to at most Ξ₂. -/
def Budget (y : V → ℚ) (b : ℕ) : Prop :=
  (∀ x, 0 ≤ y x) ∧ ∑ i, y i ≤ (b : ℚ)

end

section

variable {q : ℕ} {G : Type*} [AddCommGroup G] (g : Fin q ≃ G)

/-- Subgroup membership in the table order of Theorem 8.1. -/
noncomputable def mask (L : AddSubgroup G) : Finset (Fin q) := univ.filter fun i ↦ g i ∈ L

end

/-- Theorem 8.1 (ii) and Claim 8.A. Within budget b, charge every closed walk
of gain outside L at least one, including each occurrence of a repeated arc. -/
def ChargesWalks {V E G : Type*} [Fintype V] [AddCommGroup G]
    (D : GainMultidigraph V E G) (c : E → ℚ) (a : ℚ) (b : ℕ) (L : AddSubgroup G)
    (y : V → ℚ) : Prop :=
  Budget y b ∧ ∀ W : Walk D, W.finish = W.start → W.gain ∉ L →
    1 ≤ (W.arcs.map (arcLength D c a y)).sum

end Toll

namespace Wall

open GainGraphs

universe u v z

/-- Theorem 1.3. If Σ(D) omits a gain, at most b vertex deletions leave Σ(D − X) equal
to a proper subgroup, for all group orders between 2 and m. -/
def PackingGainsAfterDeletion (m b : ℕ) : Prop :=
  ∀ (G : Type z) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G → Fintype.card G ≤ m →
    ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (D : GainMultidigraph V E G),
      packingGains D ≠ Set.univ →
        ∃ (X : Finset V) (L : AddSubgroup G), X.card ≤ b ∧ L ≠ ⊤ ∧
          packingGains (D.deleteVerts X) = L

end Wall

namespace GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs NetworkOpt

/-- Sections 8–9 and Appendix F. Supply the original order bound and the deletion
bound from Theorem 1.3 as indices. The group table gives the current order. -/
def packingInput (m κ : ℕ) (data : Value) : Value :=
  .pair (.pair (.idx m) (.idx κ)) data

/-- Equation (F.1). A batch contains this many consecutive intervals. -/
def batchSize (m κ : ℕ) := m*κ+1

/-- Equation (F.1). Mass threshold J' in a single interval. -/
def batchMass (m κ : ℕ) := batchSize m κ ^ 2 + 1

/-- Equation (F.1). Factor for subgraph cost. -/
def Ξ₁ (m κ : ℕ) := 1 + 2 * batchSize m κ * (κ+1)

/-- Equation (F.1). Lower bound for cycle mass and upper bound for total vertex length. -/
def Ξ₂ (m κ : ℕ) := (κ+1)^2 * batchSize m κ * (batchMass m κ + 1)

variable {n e k : ℕ} {G : Type} [AddCommGroup G]

/-- Lemma 8.2. A list of simple cycles weighted by explicit rational masses. -/
structure CycleList (D : Digraph G n e) where
  count : ℕ
  C : Fin count → SimpleCycle D
  mass : Fractions count

/-- Lemma 8.2. Nonzero image in a quotient is tested by nonmembership in its kernel L. -/
def Light (P : PricedGraph G n e) (L : AddSubgroup G) (a : ℚ) (B : ℕ) (U : CycleList P.D) :=
  (∀ i, (U.C i).gain ∉ L ∧ ((U.C i).arcs.map P.price.val).sum < a ∧ 0 < U.mass.val i) ∧
  (B : ℚ) ≤ ∑ i, U.mass.val i ∧
  ∀ x, (∑ i with x ∈ (U.C i).verts, U.mass.val i) ≤ 1

/-- Section 8.1, Lemma 8.2. A cycle is specified by its nonempty list of arc indices. -/
def cyclesInput {D : Digraph G n e} (U : CycleList D) :=
  Value.pair (.vec U.count fun i ↦ .ofList (fun j ↦ .idx j.val) (U.C i).arcs) (.fractions U.mass)

/-- Claim 8.A and Claim 9.B. Charge the walks in the given priced graph. -/
def Charges (P : PricedGraph G n e) (a : ℚ) (L : AddSubgroup G) (B : ℕ) (y : Vec ℚ n) :=
  Toll.ChargesWalks P.D P.price.val a B L y

/-- Subgroup input in Claims 8.A and 9.B. Bit i is set exactly when the element
numbered i in the addition table belongs to H. -/
def subgroupInput (g : Fin k ≃ G) (H : AddSubgroup G) :=
  Value.mask (Toll.mask g H)

end GroupConstrainedIP

end GroupOptimization
