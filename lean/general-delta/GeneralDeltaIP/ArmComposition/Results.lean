import GeneralDeltaIP.ArmComposition.Decompose

/-!
# Composing labels and values on a quiet arm

Replace a positive lift of tiny trace by the binary lift carrying that
trace. The remainder contributes a private label and zero value. For
opposite traces the entire sum is already private.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Gain

theorem armComposition : ArmComposition := by
  intro G _ A quiet u hu tiny
  obtain ⟨v, lift, eq, rem⟩ := hu.extract_trace tiny
  have zero : (u - v) ∘ A.σ = 0 := by
    change u ∘ A.σ - v ∘ A.σ = 0
    rw [eq, sub_self]
  refine ⟨v, lift, eq, ?_, ?_⟩
  · rw [← map_sub]
    exact rem.private_label zero
  · have h := quiet _ rem zero
    rw [map_sub, sub_eq_zero] at h
    exact h.symm

namespace Arm

variable {G : Type} [AddCommGroup G] {A : Arm G} {t s : Transfer} {g h : G} {v w : ℤ}

theorem Lift.positive {u : Fin A.n → ℤ} (hu : A.Lift u) : A.Positive u := by
  refine ⟨hu.ker, fun a ha ↦ ?_, hu.pins⟩
  rcases hu.bits a ha with e | e <;> simp [e]

/-- The sum stays positive even when the supports overlap. -/
theorem Positive.add {u z : Fin A.n → ℤ} (hu : A.Positive u) (hz : A.Positive z) :
    A.Positive (u + z) := by
  refine ⟨by rw [mulVec_add, hu.ker, hz.ker, add_zero], ?_, ?_⟩
  · exact fun a ha ↦ add_nonneg (hu.pos a ha) (hz.pos a ha)
  · intro a ha
    rw [Pi.add_apply, hu.pins a ha, hz.pins a ha, add_zero]

/-- At a tiny sum of traces, the values add exactly and the labels add
modulo the private subgroup. -/
theorem Attains.add_tiny (left : A.Attains t g v) (right : A.Attains s h w)
    (quiet : A.Quiet) (tiny : Tiny (t + s)) :
    ∃ k, A.Attains (t + s) k (v + w) ∧ g + h - k ∈ A.privateGroup := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := left
  obtain ⟨y, hy, rfl, rfl, rfl⟩ := right
  obtain ⟨z, lift, eq, label, value⟩ := armComposition A quiet _ (hx.positive.add hy.positive) tiny
  rw [map_add] at label value
  exact ⟨_, ⟨z, lift, eq, rfl, value⟩, label⟩

/-- The sum of opposite tags is private on labels and zero on values. -/
theorem Attains.opposite (left : A.Attains t g v) (right : A.Attains (-t) h w)
    (quiet : A.Quiet) : g + h ∈ A.privateGroup ∧ v + w = 0 := by
  obtain ⟨x, hx, tx, rfl, rfl⟩ := left
  obtain ⟨y, hy, ty, rfl, rfl⟩ := right
  have zero : (x + y) ∘ A.σ = 0 := by
    change x ∘ A.σ + y ∘ A.σ = 0
    rw [tx, ty, add_neg_cancel]
  have pos := hx.positive.add hy.positive
  rw [← map_add, ← map_add]
  exact ⟨pos.private_label zero, quiet _ pos zero⟩

end Arm

end GroupOptimization.GeneralDeltaIP.Packing
