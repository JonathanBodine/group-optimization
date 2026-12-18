module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.PotentialData

/-!
# Appendix B. Integer potentials
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Finset GroupSFM

namespace Potentials

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- Appendix B. Subtract the incidence bit of the fixed vertex o from each incidence bit. -/
def layer (o : Fin n) (X : Finset (Fin n)) (v : Fin n) : ℤ :=
  (if v ∈ X then 1 else 0) - (if o ∈ X then 1 else 0)

/-- Appendix B. A set X costs f(X) − f(V) if it contains the fixed vertex o, and f(X) otherwise. -/
def layerCost (o : Fin n) (f : Finset (Fin n) → ℚ) (X : Finset (Fin n)) : ℚ :=
  f X - if o ∈ X then f univ else 0

/-- Lemma B.1. The ordered list of members records the steps, which are available
at every a ∈ G. Starting at zero, their increments sum to the endpoint r.
The list may be empty and a member may occur more than once. -/
def Walk (L : Finset (Finset (Fin n))) (o : Fin n) (labels : Fin n → G) (r : G)
    (steps : List (Finset (Fin n))) : Prop :=
  (∀ X ∈ steps, X ∈ L) ∧ (steps.map fun X ↦ ∑ v, layer o X v • labels v).sum = r

/-- Lemma B.1. One step per integer j with min φ < j ≤ max φ, in order.
The fixed vertex o shows that the ground set is nonempty. -/
def levelSets (o : Fin n) (φ : Fin n → ℤ) : List (Finset (Fin n)) :=
  let lo := univ.inf' ⟨o, mem_univ o⟩ φ
  let hi := univ.sup' ⟨o, mem_univ o⟩ φ
  ((Ioc lo hi).sort (· ≤ ·)).map (level φ)

end Potentials

open Potentials

/-- Lemma B.1 (Walks and potentials). The level sets of every feasible potential
give a walk of equal cost. Conversely the sum of the layers of any walk from
zero to r is feasible and its Lovász extension is at most the walk cost. -/
theorem walksAndPotentials (G : Type) [AddCommGroup G] [Fintype G]
    (n : ℕ) (E : List (Fin n × Fin n)) (hE : E.Nodup) (o : Fin n)
    (f : Finset (Fin n) → ℚ) (hf : SubmodularOn (domain E hE).family f) (h0 : f ∅ = 0)
    (labels : Fin n → G) (r : G) :
    let L := (domain E hE).family
    (∀ φ, Feasible E o labels r φ →
      Walk L o labels r (levelSets o φ) ∧
      ((levelSets o φ).map (layerCost o f)).sum = extension f φ) ∧
    ∀ steps, Walk L o labels r steps →
      let φ := (steps.map (layer o)).sum
      Feasible E o labels r φ ∧ extension f φ ≤ (steps.map (layerCost o f)).sum := by
  sorry

end GroupOptimization.CongruencySubmodular
