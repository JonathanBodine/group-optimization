import GeneralDeltaIP.Window.Bounds

/-!
# Exact recovery from the clipped problem

The direction certifies unboundedness only in combination with a feasible
integer starting point. Thus the feasibility call is essential even if
preprocessing has already found the direction.
-/

namespace GroupOptimization.GeneralDeltaIP.Window.Query.Valid

open Matrix Polyhedra IP

variable {I : Instance} {Δ : ℕ} {Q : Query I Δ}

theorem retained (h : Q.Valid) (hx : ∃ x, I.A *ᵥ x ≤ I.b) :
    ∃ z, (Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper) ∧
      ∀ x, I.A *ᵥ x ≤ I.b → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z := by
  obtain ⟨z,hz,ho,hd⟩ := h.nearby hx
  exact ⟨z,(Q.allows_iff z).mpr ⟨hz,hd⟩,ho⟩

theorem feasible_iff (h : Q.Valid) :
    (∃ x, I.A *ᵥ x ≤ I.b) ↔ ∃ z, Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper := by
  constructor
  · intro hx
    obtain ⟨z,hz,_⟩ := h.retained hx
    exact ⟨z,hz⟩
  rintro ⟨z,_,hz⟩
  exact ⟨z,hz.trans h.le_rhs⟩

theorem infeasible (h : Q.Valid)
    (hn : ∀ x, ¬ (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper)) :
    I.Correct .infeasible := by
  intro x hx
  obtain ⟨z,hz⟩ := h.feasible_iff.mp ⟨x,hx⟩
  exact hn z hz

theorem optimal (h : Q.Valid) {z : Vec ℤ I.n}
    (ho : (Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper) ∧
      ∀ x, Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z) :
    I.Correct (Q.recover (some z)) := by
  have hz := ho.1.2.trans h.le_rhs
  unfold recover
  cases hd : Q.ray with
  | none =>
    refine ⟨hz, fun x hx ↦ ?_⟩
    obtain ⟨y,hy,hm⟩ := h.retained ⟨x,hx⟩
    simpa [f,hd] using (hm x hx).trans (ho.2 y hy)
  | some d =>
    exact ⟨hz,h.improving d hd⟩

theorem correct (h : Q.Valid) {a : Option (Vec ℤ I.n)} (ha : Q.Best a) :
    I.Correct (Q.recover a) := by
  cases a with
  | none => exact h.infeasible ha
  | some z => exact h.optimal (z := z) ha

end GroupOptimization.GeneralDeltaIP.Window.Query.Valid
