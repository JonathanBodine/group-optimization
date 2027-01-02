import Challenges.DeltaModularIP.Shared.Charts

namespace GroupOptimization.DeltaModularIP.UniqueMinor

open Function

variable {n m : ℕ}

/-- Section D.13. The two terminals at site i have second component false for pᵢ and
true for qᵢ. -/
abbrev Terminal (n : ℕ) := Fin n × Bool

/-- Section D.13. The grid Γₘ has horizontal edges between sites and vertical edges
between levels. -/
def GridEdge (u v : Fin n × Fin (m + 1)) : Prop :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

/-- Lemma D.36. A surjection onto n labels specifies the parts. Each part occupies
a connected set of grid vertices with exactly the indicated bottom and top terminals. -/
def Realizable (part : Terminal n → Fin n) : Prop :=
  Surjective part ∧ ∃ m : ℕ, 2 ≤ m ∧ ∃ D : Fin n → Set (Fin n × Fin (m + 1)),
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    (∀ i, ∀ u ∈ D i, ∀ v ∈ D i,
      Relation.ReflTransGen (fun a b ↦ a ∈ D i ∧ b ∈ D i ∧ GridEdge a b) u v) ∧
    ∀ i u, (u.1, if u.2 then Fin.last m else 0) ∈ D i ↔ part u = i

end GroupOptimization.DeltaModularIP.UniqueMinor
