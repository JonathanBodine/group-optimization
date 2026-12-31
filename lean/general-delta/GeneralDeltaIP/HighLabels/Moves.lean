import GeneralDeltaChallenges.Arms
import GeneralDeltaIP.Atoms.Results

/-!
# Independent selection of conformal moves between two binary lifts

Exact additivity of absolute mass puts each partial sum between zero
and the full displacement. The motion and its complement thus keep
binary coordinates binary and preserve every pin.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}

/-- Any subset of a conformal family can be applied at the initial
lift, and its negative can be applied at the final lift. -/
theorem moves (hu : A.Lift u) (hv : A.Lift v) :
    ∃ (m : ℕ) (f : Fin m → Fin A.n → ℤ), (∀ i, Atom A.E (f i)) ∧
      (∀ a, ∑ i, f i a = v a - u a) ∧
      (∀ a, ∑ i, |f i a| = |v a - u a|) ∧
      (∀ i a, min 0 (v a - u a) ≤ f i a ∧ f i a ≤ max 0 (v a - u a)) ∧
      ∀ S : Finset (Fin m), A.Lift (u + ∑ i ∈ S, f i) ∧ A.Lift (v - ∑ i ∈ S, f i) := by
  have ker : A.E *ᵥ (v - u) = 0 := by rw [mulVec_sub, hu.ker, hv.ker, sub_zero]
  obtain ⟨m, f, atoms, total, mass, box⟩ := atomization A.E A.tu (v - u) ker
  refine ⟨m, f, atoms, total, mass, box, ?_⟩
  intro S
  have fit (a) : min 0 (v a - u a) ≤ (∑ i ∈ S, f i) a ∧
      (∑ i ∈ S, f i) a ≤ max 0 (v a - u a) := by
    have signed := (sum_add_sum_compl S (fun i ↦ f i a)).trans (total a)
    have size := (sum_add_sum_compl S (fun i ↦ |f i a|)).trans (mass a)
    have bound := (add_le_add (abs_sum_le_sum_abs (fun i ↦ f i a) S)
      (abs_sum_le_sum_abs (fun i ↦ f i a) Sᶜ)).trans_eq size
    simp only [Finset.sum_apply, Pi.sub_apply, abs_eq_max_neg] at signed bound ⊢
    omega
  have bits (a) (ha : a ∈ A.F) :
      ((u + ∑ i ∈ S, f i) a = 0 ∨ (u + ∑ i ∈ S, f i) a = 1) ∧
      ((v - ∑ i ∈ S, f i) a = 0 ∨ (v - ∑ i ∈ S, f i) a = 1) := by
    have := fit a
    have := hu.bits a ha
    have := hv.bits a ha
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have pin (a) (ha : a ∈ A.J) : (∑ i ∈ S, f i) a = 0 := by
    have h := fit a
    simp only [hu.pins a ha, hv.pins a ha, sub_zero, min_self, max_self] at h
    exact le_antisymm h.2 h.1
  have zero : A.E *ᵥ (∑ i ∈ S, f i) = 0 := by
    rw [mulVec_sum, sum_eq_zero fun i _ ↦ (atoms i).ker]
  exact ⟨⟨by rw [mulVec_add, hu.ker, zero, add_zero], fun a ha ↦ (bits a ha).1,
      fun a ha ↦ by rw [Pi.add_apply, hu.pins a ha, pin a ha, add_zero]⟩,
    ⟨by rw [mulVec_sub, hv.ker, zero, sub_zero], fun a ha ↦ (bits a ha).2,
      fun a ha ↦ by rw [Pi.sub_apply, hv.pins a ha, pin a ha, sub_zero]⟩⟩

end GroupOptimization.GeneralDeltaIP.Packing.HighMotion
