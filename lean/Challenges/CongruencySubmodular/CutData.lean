module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Directed cuts and their capacities (Corollary 1.3 and Lemma 5.2)
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

namespace Cuts

variable {n : ℕ}

/-- Corollary 1.3. A directed arc has ordered endpoints and nonnegative rational capacity. -/
structure Arc (n : ℕ) where
  u : Fin n
  v : Fin n
  capacity : ℚ
  nonneg : 0 ≤ capacity

/-- Equation (5.1). Only arcs leaving X contribute to its cut capacity. -/
def leaving (arcs : List (Arc n)) (X : Finset (Fin n)) : ℚ :=
  (arcs.map fun a ↦ if a.u ∈ X ∧ a.v ∉ X then a.capacity else 0).sum

/-- Equation (5.1). Subtract the weights of the selected vertices from the capacity. -/
def objective (arcs : List (Arc n)) (w : Fin n → ℚ) (X : Finset (Fin n)) : ℚ :=
  leaving arcs X - ∑ v ∈ X, w v

/-- Corollary 1.3. A list of arcs stores each capacity beside its ordered endpoints. -/
def graph (arcs : List (Arc n)) : Value :=
  .ofList (fun a ↦ .pair (.endpoints (a.u, a.v)) (.rat a.capacity)) arcs

/-- Corollary 1.3 and Lemma 5.2. A minimum source side contains s, excludes t
and has least outgoing capacity among all such sets, allowing ties. -/
def MinimumSourceSide (arcs : List (Arc n)) (s t : Fin n) (X : Finset (Fin n)) : Prop :=
  s ∈ X ∧ t ∉ X ∧ ∀ Y, s ∈ Y → t ∉ Y → leaving arcs X ≤ leaving arcs Y

/-- Corollary 1.3 and Lemma 5.2. The weighted graph pairs the list of capacitated
arcs with the vector of signed vertex weights in vertex order. -/
def weightedGraph (arcs : List (Arc n)) (w : Fin n → ℚ) : Value :=
  .pair (graph arcs) (.vec n fun v ↦ .rat (w v))

/-- Lemma 5.2. Embed the original vertices as the first n vertices of the network. -/
def original (v : Fin n) : Fin (n + 2) := v.castSucc.castSucc

/-- Lemma 5.2. Retain every original arc with its capacity. The extra arcs run
from the source, to the sink or along an implication. Their total number allows
one weight arc and two membership arcs per vertex, plus one arc per implication. -/
def Augmented (arcs : List (Arc n)) (D : Description n) (source sink : Fin (n + 2))
    (network : List (Arc (n + 2))) : Prop :=
  let given := arcs.map fun a ↦
    (⟨original a.u, original a.v, a.capacity, a.nonneg⟩ : Arc (n + 2))
  ∃ extra : List (Arc (n + 2)), network = given ++ extra ∧
    extra.length ≤ 3 * n + D.arcs.length ∧
    ∀ a ∈ extra,
      (∃ v, (a.u, a.v) = (source, original v) ∨ (a.u, a.v) = (original v, sink)) ∨
      ∃ e ∈ D.arcs, (a.u, a.v) = (original e.1, original e.2)

/-- Lemma 5.2. The separating capacity c∞ exceeds by one the total capacity
of the original arcs and the arcs encoding the weights. -/
def separatingCapacity (arcs : List (Arc n)) (w : Fin n → ℚ) : ℚ :=
  (arcs.map Arc.capacity).sum + (∑ v, |w v|) + 1

/-- Lemma 5.2, also used in Proposition A.2. For every X, adjoin the source
and leave the sink out. Feasible cuts have the common additive shift in (5.1)
and lie strictly below c∞. Violations cost at least c∞. Integral capacities
and weights give integral network capacities. -/
def Represents (arcs : List (Arc n)) (w : Fin n → ℚ) (D : Description n)
    (source : Fin (n + 2)) (network : List (Arc (n + 2))) : Prop :=
  let limit := separatingCapacity arcs w
  let shift := ∑ v, max (w v) 0
  (∀ X : Finset (Fin n),
    let capacity := leaving network (insert source (X.image original))
    (X ∈ D.family → capacity = objective arcs w X + shift ∧ capacity < limit) ∧
    (X ∉ D.family → limit ≤ capacity)) ∧
  ((∀ a ∈ arcs, a.capacity.den = 1) → (∀ v, (w v).den = 1) →
    ∀ a ∈ network, a.capacity.den = 1)

/-- Corollary 1.3 and Lemma 5.2. A flag selects bits for a network with capacities in {0, 1}
and rational registers otherwise. With all original capacities and weights zero,
the separating capacity is one. The caller can encode it by a true bit even
when no positive rational register can be formed. -/
def cutRequest (network : List (Arc n)) (source sink : Fin n) : Value :=
  let binary := network.all fun a ↦ decide (a.capacity = 0 ∨ a.capacity = 1)
  let arcs := if binary then
      Value.ofList (fun a ↦ .pair (.endpoints (a.u, a.v)) (.bit (decide (a.capacity = 1)))) network
    else graph network
  .pair (.idx n) (.pair (.pair (.bit binary) arcs) (.endpoints (source, sink)))

/-- Corollary 1.3 and Lemma 5.2. The caller must construct this exact request. Charge one full run
of the fixed cut program, but supply the minimum source side Y under consideration. -/
def cutCall (request : Value) (cost : Cost) (Y : Finset (Fin n))
    (q : Value) (a : Cost) (z : Value) : Prop :=
  q = request ∧ a = { cost with calls := 1 } ∧ z = .mask Y

/-- Corollary 1.3 and Lemma 5.2. Fix the network and the cost of running the
directed minimum-cut code on it. The program gets no external oracle.
Its chosen side certifies this cost and need not be the side used for recovery. -/
def CutRun (cut : Code) (network : List (Arc n)) (source sink : Fin n) (cost : Cost) : Prop :=
  ∃ actual, Exec silent cut (cutRequest network source sink) cost (.mask actual) ∧
    MinimumSourceSide network source sink actual

/-- Lemma 5.2. Remove the terminals and restore the original vertex indices. -/
def restriction (Y : Finset (Fin (n + 2))) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ original v ∈ Y

end Cuts

end GroupOptimization.CongruencySubmodular
