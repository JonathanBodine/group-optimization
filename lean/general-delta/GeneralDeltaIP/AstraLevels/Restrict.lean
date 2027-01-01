import GeneralDeltaChallenges.AstraLevels
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Claim 18.A. Restricting the packing and the indicator to the section. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

open RaiseSheet

theorem localLimit (J : Finset (Fin n))
    (one : T *ᵥ (fun i ↦ if i ∈ J then 1 else 0) = 0) (lim : PackLimit T J r) :
    restrictCols J T *ᵥ (1 : Fin J.card → ℤ) = 0 ∧ PackLimit (restrictCols J T) univ r := by
  constructor
  · let x : Fin n → ℤ := fun i ↦ if i ∈ J then 1 else 0
    have supp : On J x := fun i hi ↦ ite_eq_right hi
    have read : x ∘ J.orderEmbOfFin rfl = 1 := funext fun i ↦ ite_eq_left (J.orderEmbOfFin_mem rfl i)
    rw [← read, restrict_int T supp]
    exact one
  intro a g words load
  refine lim a (fun i ↦ pad J (g i)) ?_ ?_
  · intro i
    obtain ⟨_, box, ker, nz⟩ := words i
    obtain ⟨onJ, bin, eq⟩ := word box ker
    refine ⟨onJ, bin, eq, fun zero ↦ nz ?_⟩
    funext j
    rw [← at_col (g i) j, zero]
    rfl
  intro j
  by_cases hj : j ∈ J
  · obtain ⟨b, rfl⟩ : j ∈ Set.range (J.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
    simp_rw [at_col]
    exact load b
  rw [sum_eq_zero fun i _ ↦ off (g i) j hj]
  exact zero_le_one

end GroupOptimization.GeneralDeltaIP.Astra.Levels
