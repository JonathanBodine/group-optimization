import GeneralDeltaChallenges.Parallel
import GeneralDeltaChallenges.PositivePacking
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Packing on the two sides of a parallel decomposition

A restricted packing extends by zero without changing its size.
Separability splits the all-ones kernel vector into the indicators
of the two sides, which each restrict to the corresponding ones.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Gain Gain.RaiseSheet

variable {N h c : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

theorem Separable.compl (sep : Separable T B) : Separable T (univ \ B) := by
  intro x hx
  have eq : (fun i ↦ if i ∈ univ \ B then x i else 0) =
      x - (fun i ↦ if i ∈ B then x i else 0) := by
    funext i
    by_cases hi : i ∈ B <;> simp [hi]
  rw [eq, mulVec_sub, hx, sep x hx, sub_zero]

private theorem real_ones (T : Matrix (Fin h) (Fin N) ℤ) :
    realMatrix T *ᵥ (1 : Fin N → ℝ) = 0 ↔ T *ᵥ (1 : Fin N → ℤ) = 0 := by
  have cast : realMatrix T *ᵥ realGain 1 = realGain (T *ᵥ 1) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T 1 i).symm
  rw [show (1 : Fin N → ℝ) = realGain 1 by ext; simp [realGain], cast]
  simp [realGain, funext_iff]

theorem Separable.ones (sep : Separable T B) (one : T *ᵥ (1 : Fin N → ℤ) = 0) :
    restrictCols B T *ᵥ (1 : Fin B.card → ℤ) = 0 := by
  let x : Fin N → ℝ := fun i ↦ if i ∈ B then 1 else 0
  have supp : On B x := fun i hi ↦ ite_eq_right hi
  have read : x ∘ B.orderEmbOfFin rfl = 1 := funext fun i ↦ ite_eq_left (B.orderEmbOfFin_mem rfl i)
  rw [← real_ones, ← read, restrict_real T supp]
  exact sep 1 ((real_ones T).mpr one)

private theorem restrict_limit (lim : PackLimit T univ c) (F : Finset (Fin N)) :
    PackLimit (restrictCols F T) univ c := by
  intro k g words load
  refine lim k (fun i ↦ pad F (g i)) ?_ ?_
  · intro i
    obtain ⟨_, box, ker, nz⟩ := words i
    obtain ⟨_, bin, eq⟩ := word box ker
    refine ⟨fun j hj ↦ (hj (mem_univ _)).elim, bin, eq, fun zero ↦ nz ?_⟩
    funext j
    rw [← at_col (g i) j, zero]
    rfl
  intro j
  by_cases hj : j ∈ F
  · obtain ⟨b, rfl⟩ : j ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
    simp_rw [at_col]
    exact load b
  rw [sum_eq_zero fun i _ ↦ off (g i) j hj]
  exact zero_le_one

theorem Separable.sides (sep : Separable T B) (one : T *ᵥ (1 : Fin N → ℤ) = 0)
    (lim : PackLimit T univ c) :
    (restrictCols B T *ᵥ (1 : Fin B.card → ℤ) = 0 ∧ PackLimit (restrictCols B T) univ c) ∧
    (restrictCols (univ \ B) T *ᵥ (1 : Fin (univ \ B).card → ℤ) = 0 ∧
      PackLimit (restrictCols (univ \ B) T) univ c) :=
  ⟨⟨sep.ones one, restrict_limit lim B⟩, ⟨sep.compl.ones one, restrict_limit lim _⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow
