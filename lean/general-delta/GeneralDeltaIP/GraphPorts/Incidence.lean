import GeneralDeltaIP.GraphPorts.Transfers

/-! # Reading the graphic balance from port traces

An endpoint is a graph vertex, with a dummy value for unused positions.
Testing the transfers against integer potentials counts each original
arc once. On triangles the test telescopes by the cyclic order.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

open Matrix

def endpoint (G : Graph v a) : Slot a → Fin 3 → Option (Fin v)
  | .empty => fun _ ↦ none
  | .single l => ![some (G.tail l), some (G.head l), none]
  | .triple f => fun p ↦ some (G.tail (f p))

/-- Net outflow tested against an arbitrary vertex potential. -/
def net {V : Type} [Fintype I] (A : I → Fin 3 → V) (t : I → Transfer) (H : V → ℤ) :=
  ∑ i, ∑ j, t i j * H (A i j)

private theorem slot_sum (h : D.Valid (.graphic v G) K P) (i : I)
    (x : Fin a → ℤ) (H : Option (Fin v) → ℤ) :
    (∑ j, D.read x i j * H (endpoint G (D.slot i) j)) =
      ∑ l ∈ univ.filter (fun l ↦ l ∈ (D.slot i).uses),
        x l * (H (some (G.tail l)) - H (some (G.head l))) := by
  unfold Ports.read
  cases hs : D.slot i with
  | empty => simp [Slot.uses, Slot.trace]
  | single l =>
    have eq : univ.filter (fun k ↦ k ∈ (Slot.single l).uses) = {l} := by
      ext; simp [Slot.uses]
    rw [eq]
    simp [Slot.trace, endpoint, Fin.sum_univ_three, sub_eq_add_neg, mul_add]
  | triple f =>
    have inj : Function.Injective f := by
      have hd := h.distinct i
      rwa [hs, Slot.distinct] at hd
    have eq : univ.filter (fun k ↦ k ∈ (Slot.triple f).uses) = univ.image f := by
      ext; simp [Slot.uses, Set.mem_range]
    have ord : Ordered G f := h.shape.2 i f hs
    rw [eq, sum_image inj.injOn]
    simp only [Slot.trace, endpoint, Fin.sum_univ_three, ord.2,
      show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
      show (2 : Fin 3) - 1 = 1 by decide, show (0 : Fin 3) + 1 = 1 by decide,
      show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide]
    ring

variable [Fintype I]

theorem net_read (h : D.Valid (.graphic v G) K P) (x : Fin a → ℤ)
    (H : Option (Fin v) → ℤ) :
    net (fun i ↦ endpoint G (D.slot i)) (D.read x) H =
      ∑ l, x l * (H (some (G.tail l)) - H (some (G.head l))) := by
  unfold net
  simp_rw [slot_sum h, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  obtain ⟨i, hi⟩ := h.cover l
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
  intro j _ ne
  exact ite_eq_right fun hj ↦ Set.disjoint_left.mp (h.apart _ _ ne) hj hi

theorem balance (h : D.Valid (.graphic v G) K P) (x : Fin a → ℤ) :
    Kernel (.graphic v G) x ↔
      ∀ H, net (fun i ↦ endpoint G (D.slot i)) (D.read x) H = 0 := by
  have eq (H : Option (Fin v) → ℤ) :
      net (fun i ↦ endpoint G (D.slot i)) (D.read x) H =
        -((H ∘ some) ⬝ᵥ (G.incidence *ᵥ x)) := by
    rw [net_read h, dotProduct_mulVec, dotProduct, ← sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    simp [vecMul, dotProduct, Polyhedra.Digraph.incidence, mul_sub, sum_sub_distrib]
    ring
  have ker : Kernel (.graphic v G) x ↔ G.incidence *ᵥ x = 0 := by
    simp [Kernel, Matrix.map]
    rfl
  rw [ker]
  constructor
  · intro hx H
    rw [eq, hx, dotProduct_zero, neg_zero]
  intro hx
  funext j
  have test := hx (fun u ↦ if some j = u then 1 else 0)
  rw [eq] at test
  simpa [dotProduct] using test

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts
