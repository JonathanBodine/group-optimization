import GeneralDeltaChallenges.ForestPolarity

/-! # Signs along the paths of a rooted forest -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset ForestLift
open scoped Classical

variable {N m : ℕ}

theorem mulSign {x y : ℚ} (hx : polarity x) (hy : polarity y) : polarity (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [polarity]

private theorem prodSign {I : Type} (S : Finset I) (c : I → ℚ) (h : ∀ i, polarity (c i)) :
    polarity (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp [polarity]
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact mulSign (h i) ih

theorem paintSign (M : Fin m → Fin N → ℚ) (e : Fin N) (v : Fin m) :
    polarity (paint M e v) := by
  unfold paint
  split <;> simp [polarity]

theorem factorSign (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ) (e : Fin N) :
    polarity (factor a z M e) := by
  unfold factor
  rcases mulSign (paintSign M e (a e)) (paintSign M e (z e)) with h | h <;> simp [h,polarity]

theorem jumpSign (a z : Fin N → Fin m) (J : Fin m → Finset (Fin N))
    (M : Fin m → Fin N → ℚ) (v : Fin m) : polarity (jump a z J M v) :=
  prodSign (J v) _ (factorSign a z M)

theorem scaleSign (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ)
    (w : Fin m → ℚ) (hw : ∀ t, polarity (w t)) (v : Fin m) : polarity (scale J M w v) :=
  prodSign (J v) (fun e ↦ w v * paint M e v) fun e ↦ mulSign (hw v) (paintSign M e v)

theorem tipSign (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (M : Fin m → Fin N → ℚ) (w : Fin m → ℚ) (hw : ∀ t, polarity (w t)) (e : Fin N) :
    polarity (tip T a z M w e) := by
  unfold tip
  split
  · exact mulSign (hw _) (paintSign _ _ _)
  split
  · exact mulSign (hw _) (paintSign _ _ _)
  exact Or.inl rfl

theorem turn_ok : Turn := by
  intro m T c hc
  refine ⟨fun v ↦ prodSign (T.P v).toFinset c hc,?_⟩
  intro v hv
  have mem : v ∈ T.P v := hv
  have off : v ∉ (T.P (T.up v)).toFinset := by simp [T.prev]
  have eq : (T.P v).toFinset = insert v (T.P (T.up v)).toFinset := by
    ext t
    by_cases h : t = v <;> simp [T.prev,h,mem]
  rw [turn,eq,prod_insert off]
  rfl

end GroupOptimization.GeneralDeltaIP.ForestCode
