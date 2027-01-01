import GeneralDeltaChallenges.AstraWalksPaths

/-! # Lemma M.7. Cheap surviving subgraphs -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset
open scoped Classical

def tolerance (g c : ℕ) := g*c+1

/-- Indexed from 1. Index zero is unused here. -/
def detourThreshold (g c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | s+2 => 1 + 3*(s+1)*(c+1)*(detourThreshold g c (s+1) + 2*tolerance g c + 1)

def cycleBudget (g c : ℕ) := 4 * detourThreshold g c (c+1)

def weightBudget (g c : ℕ) := 1 + 3*tolerance g c*(c+1)

variable {G : Type} [AddCommGroup G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G}

def Survives (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℝ) (a : ℝ) (g c : ℕ) : Prop :=
  ∃ S : Finset (Fin e), (∑ i ∈ S, d i) ≤ weightBudget g c * a ∧
    ∀ X : Finset (Fin n), X.card ≤ c →
      ∃ C : SimpleCycle D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

def Many (C : Fin t → SimpleCycle D) (U : Finset (Fin t)) (s : ℕ) : Prop :=
  ∃ A ⊆ U, s ≤ A.card ∧ (A : Set (Fin t)).Pairwise fun i j ↦ Disjoint (C i).verts (C j).verts

def CheapSubgraph : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] {n e t : ℕ}
    (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℝ) (a : ℝ)
    (C : Fin t → SimpleCycle D) (w : Fin t → ℝ) (g c s : ℕ),
    0 ≤ d → 0 < a → 2 ≤ g → Fintype.card G ≤ g → 1 ≤ c → 1 ≤ s → s ≤ c+1 →
    (∀ i, (C i).gain ≠ 0 ∧ ((C i).arcs.map d).sum < a ∧ 0 < w i) →
    (detourThreshold g c s : ℝ) ≤ ∑ i, w i →
    (∀ v, (∑ i with v ∈ (C i).verts, w i) ≤ 1) →
    Many C univ s ∨ Survives D d a g c

end GroupOptimization.GeneralDeltaIP.AstraWalks
