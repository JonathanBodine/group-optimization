import GeneralDeltaChallenges.SignedExtension
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Making a coordinate projection faithful on a real kernel

Choose as many auxiliary coordinates as possible to fix at zero while
preserving all projections. A nonzero vector in the remaining kernel
with zero projection would allow one further coordinate to be fixed.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset Gain

/-- Pinning redundant coordinates retains every projected vector and
leaves a unique lift for each one. -/
theorem faithfulPins : FaithfulPins := by
  classical
  intro n e N A π
  let ok := fun J : Finset (Fin n) ↦ (∀ i, π i ∉ J) ∧
    ∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 →
      ∃ y : Fin n → ℝ, realMatrix A *ᵥ y = 0 ∧ y ∘ π = x ∘ π ∧ ∀ j ∈ J, y j = 0
  let choices := univ.powerset.filter ok
  have mem (J) : J ∈ choices ↔ ok J := by simp [choices]
  have empty : ok ∅ := ⟨by simp, fun x hx ↦ ⟨x, hx, rfl, by simp⟩⟩
  obtain ⟨J, hJ, best⟩ := choices.exists_max_image card ⟨∅, (mem _).mpr empty⟩
  obtain ⟨aux, lift⟩ := (mem J).mp hJ
  refine ⟨J, aux, lift, ?_⟩
  intro x ker proj pins
  funext j
  change x j = 0
  by_contra nz
  have fresh : j ∉ J := fun h ↦ nz (pins j h)
  have extra : ok (insert j J) := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with eq | old
      · exact nz (eq ▸ (show x (π i) = 0 from congrFun proj i))
      exact aux i old
    intro v hv
    obtain ⟨y, hy, eq, zeros⟩ := lift v hv
    refine ⟨y - (y j / x j) • x, ?_, ?_, ?_⟩
    · rw [mulVec_sub, mulVec_smul, ker, hy, smul_zero, sub_zero]
    · change y ∘ π - (y j / x j) • (x ∘ π) = v ∘ π
      rw [proj, smul_zero, sub_zero, eq]
    intro i hi
    rcases mem_insert.mp hi with rfl | old
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self]
    simp [zeros i old, pins i old]
  have le := best _ ((mem _).mpr extra)
  rw [card_insert_of_notMem fresh] at le
  exact (Nat.not_succ_le_self _) le

end GroupOptimization.GeneralDeltaIP.Packing
