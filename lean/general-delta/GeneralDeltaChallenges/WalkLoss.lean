import GeneralDeltaChallenges.WalkLP

/-! # Counting missed traffic and finding a root with low loss -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset WalkLP
open scoped Classical

def misses {V : Type} [Fintype V] (f : Node V → Node V → ℤ) (S : Finset V) : ℤ :=
  ∑ u, ∑ v, if u.1 ∉ S ∧ v.1 ∉ S then f u v else 0

/-- The independent set may also contain vertices outside the active region. -/
def MissedArcs : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
    (model G A w).Cert Z → ∀ S : Finset V, Independent G S →
      (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) =
        2 * ∑ z, misses (traffic G A Z z) S

def CheapRootOfEq : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
    (model G A w).Cert Z → ∀ S : Finset V,
      (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) =
        2 * ∑ z, misses (traffic G A Z z) S →
    ∀ K : ℕ, 0 < ∑ z, amount Z z →
      (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤
        2 * (K : ℤ) * ∑ z, amount Z z →
      ∃ z, 0 < amount Z z ∧ misses (traffic G A Z z) S ≤ (K : ℤ) * amount Z z

def CheapRoot : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
    (model G A w).Cert Z → ∀ S : Finset V, Independent G S →
    ∀ K : ℕ, 0 < ∑ z, amount Z z →
      (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤
        2 * (K : ℤ) * ∑ z, amount Z z →
      ∃ z, 0 < amount Z z ∧ misses (traffic G A Z z) S ≤ (K : ℤ) * amount Z z

end GroupOptimization.GeneralDeltaIP.Stable
