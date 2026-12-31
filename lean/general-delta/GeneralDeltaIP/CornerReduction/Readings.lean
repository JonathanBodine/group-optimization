import GeneralDeltaChallenges.CornerPacking
import GeneralDeltaIP.OrderPorts.Corners

/-! # Cographic readings in the corner model

Use the geometric identity for cographic ports to interpret the
readings of a tension as cyclic differences. A nonzero tag supplies
a nonempty slot, hence a base vertex for padding the empty slots.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.CornerReduction

open Finset Assembly StarRefinement OrderPort

variable {G I : Type} [AddCommGroup G] {a v q : ℕ}
    {P : Tables I a G} {D : Graph v a}

theorem vertex [Fintype I] (D : Graph v a) {z : Fin a → ℤ} {τ : I → Tag G}
    (ok : ∀ i, (P.entry i).allow (P.read z i) (τ i)) (nz : ∑ i, (τ i).2 ≠ 0) :
    Nonempty (Fin v) := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero nz
  cases eq : P.slot i with
  | empty =>
    have h := ok i
    rw [Slots.read, eq] at h
    exact (hi (congrArg Prod.snd ((P.entry i).trivial _ h))).elim
  | single e => exact ⟨D.tail e⟩
  | triple f => exact ⟨D.tail (f 0)⟩

/-- The ports used for the geometric identity only need to allow zero. -/
theorem reading (hs : P.Shape (.cographic v D)) (base : Fin v) (p : Fin v → ℤ) (i : I) :
    P.read (tension D p) i = Corner.delta (p ∘ corners D base (P.slot i)) := by
  let Q : Ports I a 1 := ⟨P.slot, fun _ _ ↦ 0, fun _ t ↦ t = 0⟩
  have impossible (x) (hx : Q.Feasible (.cographic v D) x) : False := by
    obtain ⟨j, ne⟩ := hx.2.2
    exact ne (hx.2.1 j)
  have valid : Q.Valid (.cographic v D) 0 (fun _ ↦ False) := by
    refine ⟨hs, P.distinct, P.apart, P.cover, fun _ ↦ rfl, ?_, ?_,
      fun _ h ↦ h.elim, fun x hx ↦ (impossible x hx).elim, ?_⟩
    · intro _ s t h g
      exact (congrArg₂ (· + ·) (show s = 0 from h) (show t = 0 from g)).trans (add_zero _)
    · intro j t h
      rw [show t = 0 from h]
      exact P.fits j _ _ (P.entry j).zero
    intro m x hx _
    by_contra! h
    exact impossible _ (hx ⟨0, h⟩)
  exact funext (read_tension valid base p i)

theorem rule [Fintype I] (hs : P.Shape (.cographic v D)) (base : Fin v)
    (hr : P.Rule (.cographic v D) q) :
    Corner.Rule P.entry (fun i ↦ corners D base (P.slot i)) q := by
  intro p b request zero
  refine hr (tension D p) b ⟨p, fun _ ↦ rfl⟩ (fun i ↦ ?_) zero
  rw [reading hs base]
  exact request i

end GroupOptimization.GeneralDeltaIP.Packing.CornerReduction
