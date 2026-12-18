import GroupOptimization.Minimization.Solver

/-!
# Rational directed cuts with vertex weights

Paper I, Corollary 1.3. Arc lists may contain loops or parallel copies. In a
two-terminal network the source and sink are additional vertices. We encode
a cut by its free vertices, implicitly including the source and excluding the sink.
-/

namespace GroupOptimization.GroupSFM.Cut

open SchrijverSFM

variable {n : ℕ}

/-- Directed endpoints and a capacity. -/
abbrev Edge (n : ℕ) := (Fin n × Fin n) × ℚ

def Nonnegative (arcs : List (Edge n)) : Prop := ∀ a ∈ arcs, 0 ≤ a.2

def price (X : Finset (Fin n)) (a : Edge n) :=
  if a.1.1 ∈ X ∧ a.1.2 ∉ X then a.2 else 0

def leaving (arcs : List (Edge n)) (X : Finset (Fin n)) :=
  (arcs.map (price X)).sum

theorem price_nonneg {a : Edge n} (ha : 0 ≤ a.2) (X) : 0 ≤ price X a := by
  unfold price
  split
  · exact ha
  · exact le_rfl

theorem price_submodular {a : Edge n} (ha : 0 ≤ a.2) (X Y : Finset (Fin n)) :
    price (X ∩ Y) a + price (X ∪ Y) a ≤ price X a + price Y a := by
  by_cases hx : a.1.1 ∈ X <;> by_cases hy : a.1.1 ∈ Y <;>
    by_cases h : a.1.2 ∈ X <;> by_cases k : a.1.2 ∈ Y <;>
    simp [price, hx, hy, h, k, ha]

variable {arcs : List (Edge n)}

theorem leaving_nonneg (h : Nonnegative arcs) (X) : 0 ≤ leaving arcs X := by
  refine List.sum_nonneg fun q hq ↦ ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact price_nonneg (h _ ha) X

theorem leaving_le (h : Nonnegative arcs) (X) :
    leaving arcs X ≤ (arcs.map Prod.snd).sum := by
  apply List.sum_le_sum
  intro a ha
  unfold price
  split
  · exact le_rfl
  · exact h _ ha

theorem leaving_submodular (h : Nonnegative arcs) : Submodular (leaving arcs) := by
  intro X Y
  unfold leaving
  rw [← List.sum_map_add, ← List.sum_map_add]
  exact List.sum_le_sum fun a ha ↦ price_submodular (h _ ha) X Y

theorem leaving_append (a b : List (Edge n)) (X) :
    leaving (a ++ b) X = leaving a X + leaving b X := by
  simp [leaving]

/-- Instance of the weighted objective, before membership constraints. -/
structure Weighted (n : ℕ) where
  arcs : List (Edge n)
  weight : Fin n → ℚ
  nonneg : Nonnegative arcs

namespace Weighted

def cost (W : Weighted n) (X : Finset (Fin n)) :=
  leaving W.arcs X - ∑ v ∈ X, W.weight v

theorem submodular (W : Weighted n) : Submodular W.cost := by
  intro X Y
  have h := leaving_submodular W.nonneg X Y
  have he := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := W.weight)
  unfold cost
  linarith

theorem onFamily (W : Weighted n) (L : Finset (Finset (Fin n))) :
    SubmodularOn L W.cost :=
  fun X Y _ _ ↦ W.submodular X Y

end Weighted

/-- A directed network with two additional terminals. Source, sink and direct
source-to-sink capacities are kept separately from the internal arc list. -/
structure Network (n : ℕ) where
  arcs : List (Edge n)
  source : Fin n → ℚ
  sink : Fin n → ℚ
  direct : ℚ
  internal_nonneg : Nonnegative arcs
  source_nonneg : ∀ v, 0 ≤ source v
  sink_nonneg : ∀ v, 0 ≤ sink v
  direct_nonneg : 0 ≤ direct

namespace Network

def capacity (N : Network n) (X : Finset (Fin n)) :=
  leaving N.arcs X + (∑ v, if v ∈ X then N.sink v else N.source v) + N.direct

end Network

end GroupOptimization.GroupSFM.Cut
