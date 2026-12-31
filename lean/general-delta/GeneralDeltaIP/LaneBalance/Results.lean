import GeneralDeltaIP.LaneBalance.Slots
import GeneralDeltaIP.GraphPorts.Network

/-! # Testing lane balance by vertex potentials

The contribution of an arc to the net transfer is the difference
between its two endpoint potentials. Thus balance of a set of arcs
is exactly the graphic kernel condition on its assembled word.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] [Fintype I] {a k v : ℕ}
    {P : Tables I a G} (N : Network P k A) {D : Graph v a}

/-- The incidence identity uses only the geometry of the slots.
Apply it to ports on these slots allowing just the zero transfer. -/
private theorem balance (hs : P.Shape (.graphic v D)) (z : Fin a → ℤ) :
    Kernel (.graphic v D) z ↔ ∀ φ, net (fun i ↦ endpoint D (P.slot i)) (P.read z) φ = 0 := by
  let Q : Ports I a 1 := ⟨P.slot, fun _ _ ↦ 0, fun _ t ↦ t = 0⟩
  have impossible (x) (hx : Q.Feasible (.graphic v D) x) : False := by
    obtain ⟨i, ne⟩ := hx.2.2
    exact ne (hx.2.1 i)
  have valid : Q.Valid (.graphic v D) 0 (fun _ ↦ False) := by
    refine ⟨hs, P.distinct, P.apart, P.cover, fun _ ↦ rfl, ?_, ?_,
      fun _ h ↦ h.elim, fun x hx ↦ (impossible x hx).elim, ?_⟩
    · intro _ s t h g
      exact (congrArg₂ (· + ·) (show s = 0 from h) (show t = 0 from g)).trans (add_zero _)
    · intro i t h
      exact ⟨0, (Hub.slot_zero (P.slot i)).trans (show t = 0 from h).symm⟩
    intro m x hx _
    by_contra! h
    exact impossible _ (hx ⟨0, h⟩)
  exact GraphPorts.balance valid z

private theorem net_transfers (S : Finset A) (φ : Option (Fin v) → ℤ) :
    net (fun i ↦ endpoint D (P.slot i)) (transfers N S) φ =
      (∑ e ∈ S, φ ((channels N D).vertex ((channels N D).first e))) -
        ∑ e ∈ S, φ ((channels N D).vertex ((channels N D).last e)) := by
  have eq : transfers N S = ∑ e ∈ S, single (N.slot e) (root (N.src e) (N.dst e)) := by
    funext i
    simp [transfers, sum_filter, Finset.sum_apply, single]
  rw [eq, net_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ ↦ net_single _ _ _ _

theorem kernel_iff (hs : P.Shape (.graphic v D)) (S : Finset A) :
    (∀ φ : Option (Fin v) → ℤ,
      (∑ e ∈ S, φ ((channels N D).vertex ((channels N D).first e))) =
        ∑ e ∈ S, φ ((channels N D).vertex ((channels N D).last e))) ↔
    ∃ z, Kernel (.graphic v D) z ∧ P.read z = transfers N S := by
  constructor
  · intro h
    obtain ⟨z, eq⟩ := realize_readings N S
    refine ⟨z, (balance hs z).mpr (fun φ ↦ ?_), eq⟩
    rw [eq, net_transfers, sub_eq_zero]
    exact h φ
  rintro ⟨z, ker, eq⟩ φ
  have test := (balance hs z).mp ker φ
  rwa [eq, net_transfers, sub_eq_zero] at test

end GroupOptimization.GeneralDeltaIP.Packing.Lanes
