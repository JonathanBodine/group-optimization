import GeneralDeltaIP.PureWire.Basis
import GeneralDeltaIP.WiredSheet.Read

/-! # Adding measurements at ground

Outside a retained set, give each new measurement the base literal
as both endpoints. These measurements have zero readings and create
no arcs between nonfixed literals. Old links still witness grounding.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.PureJoin

open Finset Gain

variable {N A : ℕ} {V : Type} (F : Finset (Fin N)) (D : Wiring V F.card)

private def fill (base : V) (s : Fin F.card → V) (i : Fin N) : V :=
  if hi : i ∈ F then s ((F.orderIsoOfFin rfl).symm ⟨i, hi⟩) else base

private theorem at_col (base : V) (s : Fin F.card → V) (j : Fin F.card) :
    fill F base s (F.orderEmbOfFin rfl j) = s j := by
  let e := F.orderIsoOfFin rfl
  change (if hi : (e j).val ∈ F then s (e.symm ⟨(e j).val, hi⟩) else base) = s j
  simp [(e j).property]

def extend : Wiring V N where
  rev := D.rev
  inv := D.inv
  base := D.base
  fixed := D.fixed
  src := fill F D.base D.src
  dst := fill F D.base D.dst

theorem core {B : Finset (Fin N)} (miss : ∀ i ∈ B, i ∉ F) : (extend F D).Core B := by
  intro i hi
  simp [extend, fill, miss i hi]

theorem reading (p : V → ℝ) :
    (extend F D).read p ∘ F.orderEmbOfFin rfl = D.read p := by
  funext j
  simp [Wiring.read, extend, at_col]

theorem supported (p : V → ℝ) : On F ((extend F D).read p) := by
  intro i hi
  simp [Wiring.read, extend, fill, hi]

private theorem goes (j : Fin F.card) (v w : V) :
    (extend F D).Goes (F.orderEmbOfFin rfl j) v w ↔ D.Goes j v w := by
  simp [Wiring.Goes, extend, at_col]

theorem grounded (hg : D.Grounded A) : (extend F D).Grounded A := by
  intro v
  obtain ⟨k, le, path⟩ := hg v
  refine ⟨k, le, ?_⟩
  clear le
  induction path with
  | root fixed => exact .root fixed
  | @step _ _ _ j link _ ih =>
    refine .step (e := F.orderEmbOfFin rfl j) ?_ ih
    simpa only [Wiring.Link, goes] using link

private theorem arcs (v w : V) : (extend F D).Arc v w ↔ D.Arc v w := by
  constructor
  · rintro ⟨nv, nw, i, edge⟩
    have inF : i ∈ F := by
      by_contra hi
      have atBase : (extend F D).Core {i} := core F D (by simpa)
      exact atBase.outside edge nv (mem_singleton_self _)
    obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact inF
    exact ⟨nv, nw, j, (goes F D j v w).mp edge⟩
  rintro ⟨nv, nw, j, edge⟩
  exact ⟨nv, nw, _, (goes F D j v w).mpr edge⟩

theorem graph : (extend F D).graph = D.graph := by
  have same : (extend F D).Arc = D.Arc := funext fun v ↦ funext fun w ↦ propext (arcs F D v w)
  unfold Wiring.graph
  congr 1
  exact funext fun v ↦ funext fun w ↦ by rw [same]

end GroupOptimization.GeneralDeltaIP.Flow.PureJoin
