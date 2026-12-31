import GeneralDeltaIP.GraphPorts.Incidence

/-! # A directed graph on signed trace positions

A positive position leads to a negative position at the same port
through a paid root. A negative position leads to a positive one
through any reversible correction with the required imbalance.
Alternation forces a paid transfer in every closed walk.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

variable {V : Type} [Fintype I] {A : I → Fin 3 → V}

theorem net_sum {α : Type} (s : Finset α) (f : α → I → Transfer) (H : V → ℤ) :
    net A (∑ j ∈ s, f j) H = ∑ j ∈ s, net A (f j) H := by
  induction s using Finset.induction_on with
  | empty => simp [net]
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, ← ih]
    simp [net, add_mul, sum_add_distrib]

def single (i : I) (t : Transfer) : I → Transfer := fun j ↦ if i = j then t else 0

theorem net_single (i : I) (p q : Fin 3) (H : V → ℤ) :
    net A (single i (root p q)) H = H (A i p) - H (A i q) := by
  unfold net
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [single, root, sub_mul, sum_sub_distrib]
  intro j _ ne
  simp [single, Ne.symm ne]

/-- The endpoints can be joined using reversible transfers alone. -/
def Joined (D : Ports I a n) (A : I → Fin 3 → V) (u w : V) : Prop :=
  ∃ t : I → Transfer, (∀ i, D.Free i (t i)) ∧ ∀ H, net A t H = H u - H w

theorem join_refl (h : D.Valid (.graphic v G) K P) (A : I → Fin 3 → V) (u : V) :
    Joined D A u u :=
  ⟨0, fun i ↦ ⟨h.zero i, by simpa using h.zero i⟩, fun H ↦ by simp [net]⟩

theorem join_symm {u w : V} (j : Joined D A u w) : Joined D A w u := by
  obtain ⟨t, ht, eq⟩ := j
  refine ⟨-t, fun i ↦ ⟨(ht i).2, by simpa using (ht i).1⟩, fun H ↦ ?_⟩
  have neg : net A (-t) H = -net A t H := by simp [net, sum_neg_distrib]
  rw [neg, eq, neg_sub]

theorem join_trans (h : D.Valid (.graphic v G) K P) {u w z : V}
    (j : Joined D A u w) (l : Joined D A w z) : Joined D A u z := by
  obtain ⟨t, ht, eq⟩ := j
  obtain ⟨r, hr, er⟩ := l
  refine ⟨t + r, fun i ↦ ⟨h.add _ _ _ (ht i).1 (hr i).1, ?_⟩, fun H ↦ ?_⟩
  · rw [Pi.add_apply, neg_add]
    exact h.add _ _ _ (ht i).2 (hr i).2
  have add : net A (t + r) H = net A t H + net A r H := by
    simp [net, add_mul, sum_add_distrib]
  rw [add, eq, er, sub_add_sub_cancel]

theorem join_root (h : D.Valid (.graphic v G) K P) {i : I} {p q : Fin 3}
    (fr : D.Free i (root p q)) : Joined D A (A i p) (A i q) := by
  refine ⟨single i (root p q), fun j ↦ ?_, net_single i p q⟩
  by_cases eq : i = j
  · subst j
    simpa [single] using fr
  simp [single, eq, Ports.Free, h.zero]

/-- The first component records the sign, with true for the positive token. -/
abbrev Token (I : Type) := Bool × I × Fin 3

def graph (D : Ports I a n) (A : I → Fin 3 → V) : Digraph (Token I) where
  Adj x y :=
    (x.1 = true ∧ y.1 = false ∧ x.2.1 = y.2.1 ∧ D.Paid x.2.1 (root x.2.2 y.2.2)) ∨
    (x.1 = false ∧ y.1 = true ∧ Joined D A (A x.2.1 x.2.2) (A y.2.1 y.2.2))

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts
