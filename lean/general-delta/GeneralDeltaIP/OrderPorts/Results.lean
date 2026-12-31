import GeneralDeltaIP.OrderPorts.Extremes
import GeneralDeltaIP.OrderPorts.Signals

/-!
# From cographic ports to an order display

Use the comparison preorder on the existing vertices and one occurrence
per slot. Tied centers do not introduce extra extreme classes. If there
are no signals to display, the empty preorder suffices.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Assembly StarRefinement OrderPort

private theorem empty_order_display {K n : ℕ} {P : (Fin n → ℝ) → Prop}
    (empty : ¬ ∃ y, P y) : OrderDisplay K P := by
  refine ⟨0, 0, inferInstance, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · intro m U up _
    by_cases pos : 0 < m
    · obtain ⟨x, _⟩ := (up ⟨0, pos⟩).2.1
      exact Fin.elim0 x
    omega
  · exact ⟨∅, ∅, by simp, by simp, fun x ↦ Fin.elim0 x⟩
  · exact fun y hy ↦ (empty ⟨y, hy⟩).elim

theorem orderPorts : OrderPorts := by
  intro I _ a n v K D G P h
  by_cases seen : ∃ y, P y
  case neg => exact empty_order_display seen
  obtain ⟨y, hy⟩ := seen
  obtain ⟨z, feasible, _⟩ := h.visible y hy
  obtain ⟨i, nonzero⟩ := feasible.2.2
  have vertex : Nonempty (Fin v) := by
    unfold Ports.read at nonzero
    cases eq : D.slot i with
    | empty => rw [eq] at nonzero; exact (nonzero rfl).elim
    | single e => exact ⟨G.tail e⟩
    | triple f => exact ⟨G.tail (f 0)⟩
  obtain ⟨base⟩ := vertex
  obtain ⟨tag, signal⟩ := signals h base
  let f := (Fintype.equivFin I).symm
  refine ⟨v, Fintype.card I, order D G, occ D G base ∘ f, tag ∘ f, ?_, extremes h base, ?_⟩
  · intro m U proper unique
    apply cut_bound h base m U proper
    intro l
    obtain ⟨j, rfl⟩ := f.surjective l
    exact unique j
  · intro w hw
    obtain ⟨p, inc, read⟩ := signal w hw
    exact ⟨p, inc, fun j ↦ read (f j)⟩

end GroupOptimization.GeneralDeltaIP.Packing
