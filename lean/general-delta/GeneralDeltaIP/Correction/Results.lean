import GeneralDeltaChallenges.Correction
import GeneralDeltaIP.ArmComposition.Results
import GeneralDeltaIP.ArmRounding.Results
import GeneralDeltaIP.ReservedLabels.Results

/-!
# Generating private corrections by paired midpoint lifts

Fix a lift at twice the trace. Pair it with each private lift and
split their sum into two lifts at the desired trace. Both have the
prescribed value by comparison with the reverse motion. Subtracting
the pair obtained with the zero private lift cancels the fixed label.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Gain

/-- On the reversible box every lift has the quoted value. -/
theorem Motion.forced_value {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}
    (M : Motion A m J) (quiet : A.Quiet) {t : Transfer} (mem : t ∈ M.space)
    (box : Box (2 * J + 2) t) {u : Fin A.n → ℤ} (hu : A.Lift u) (tr : u ∘ A.σ = t) :
    A.value u = (M.price t).2 := by
  have tag : A.Attains t (A.label u) (A.value u) := ⟨u, hu, tr, rfl, rfl⟩
  have rev := M.linear (-t) (M.space.neg_mem mem) (fun i ↦ by simpa using box i)
  have eq := (tag.opposite rev quiet).2
  rw [map_neg, Prod.snd_neg] at eq
  omega

theorem armCorrection : ArmCorrection := by
  intro G _ A m J M quiet t mem box
  have small : Box (2 * J + 2) t := fun i ↦ (box i).trans (by omega)
  have twice : Box (2 * J + 2) (t + t) := by
    intro i
    rw [Pi.add_apply]
    have hi := box i
    exact (abs_add_le _ _).trans (by omega)
  obtain ⟨u, hu, tr, _, _⟩ := M.linear (t + t) (M.space.add_mem mem mem) twice
  unfold Arm.privateGroup
  apply paired_labels (b := A.label u)
  · exact ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl, map_zero _⟩
  · rintro _ ⟨v, hv, zero, rfl⟩
    have read : u ∘ A.σ + v ∘ A.σ = (2 : ℤ) • t := by rw [tr, zero, add_zero, two_smul]
    obtain ⟨x, y, hx, hy, total, tx, ty, _⟩ :=
      armRounding.midpoint A.σ A.tu A.full hu hv read
    refine ⟨A.label x, ⟨x, hx, tx, rfl, M.forced_value quiet mem small hx tx⟩,
      A.label y, ⟨y, hy, ty, rfl, M.forced_value quiet mem small hy ty⟩, ?_⟩
    rw [← map_add, total, map_add]

end GroupOptimization.GeneralDeltaIP.Packing
