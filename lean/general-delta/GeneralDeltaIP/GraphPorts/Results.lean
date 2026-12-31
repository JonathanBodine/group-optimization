import GeneralDeltaIP.GraphPorts.Limit
import GeneralDeltaIP.GraphPorts.Visible

/-! # The graphic port display

Use the signed positions as vertices, numbering them only at the
display interface. Each sign of a position carries the same tag.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset GraphPorts

/-- Reindex a graph on a finite type while preserving live sets and
the limit on disjoint packings. -/
private theorem number_graph {V : Type} [Fintype V] {n K : ℕ}
    {P : (Fin n → ℝ) → Prop} (D : Digraph V) (tag : V → Fin n)
    (lim : Limit (Live D) K)
    (see : ∀ y, P y → ∃ S, Live D S ∧ ∀ u ∈ S, y (tag u) ≠ 0) :
    GraphDisplay K P := by
  classical
  let ρ := Fintype.equivFin V
  let F : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (ρ.symm i) (ρ.symm j)⟩
  refine ⟨_, F, tag ∘ ρ.symm, ?_, ?_⟩
  · intro m f live pw
    apply lim m (fun j ↦ (f j).image ρ.symm)
    · intro j
      refine ⟨(live j).1.image _, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨l, hl, edge⟩ := (live j).2 i hi
      exact ⟨ρ.symm l, mem_image_of_mem _ hl, edge⟩
    intro i j ne
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, eq⟩ := mem_image.mp hy
    exact disjoint_left.mp (pw ne) hu (ρ.symm.injective eq ▸ hv)
  intro y hy
  obtain ⟨S, live, active⟩ := see y hy
  refine ⟨S.image ρ, ⟨live.1.image _, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, edge⟩ := live.2 i hi
    exact ⟨ρ j, mem_image_of_mem _ hj, by simpa [F] using edge⟩
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  simpa using active i hi

/-- Every graphic port system gives a directed display with the same
integral packing limit. -/
theorem graphPorts : GraphPorts := by
  intro I _ a n v K D G P h
  apply number_graph (graph D (ends D G)) (fun u ↦ D.tag u.2.1 u.2.2) (graph_limit h)
  intro y hy
  obtain ⟨x, hx, small, tag⟩ := h.visible y hy
  obtain ⟨S, live, active⟩ := active_live h hx small ((balance h x).mp hx.1)
  refine ⟨S, live, fun u hu ↦ ?_⟩
  have unit := tag _ _ (active u hu)
  intro zero
  rw [zero, abs_zero] at unit
  exact zero_ne_one unit

end GroupOptimization.GeneralDeltaIP.Packing
