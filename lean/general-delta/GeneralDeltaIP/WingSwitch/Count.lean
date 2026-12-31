import GeneralDeltaIP.PieceLimit.Results
import GeneralDeltaIP.WitnessWord.Results

/-! # Charging the exceptional private blocks

An empty block never contributes. For a nonempty block, a zero total
export costs a unit of packing, and otherwise the diagnostic word
detects any nonzero signed price. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}
variable {I : Type} {x : Fin N → ℤ} {π : Fin N → I} {b : I} {c : ℕ}

variable [Fintype I] (D : Wings I M P) (x : Fin N → ℤ) (η : Fin r → ℤ)

def Wings.quiet : Finset I :=
  univ.filter fun i ↦ portion D.owner i 1 ≠ 0 ∧ P *ᵥ portion D.owner i 1 = 0

def Wings.charge (i : I) : ℤ :=
  (if i ∈ D.quiet then 1 else 0) + |D.polarity i ⬝ᵥ D.value i x| +
    |η ⬝ᵥ D.value i x| + |η ⬝ᵥ D.value i 1|

theorem Wings.sum_charge (one : M *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c)
    {k : ℕ} (h : D.cost x D.polarity + D.cost x (fun _ ↦ η) + D.cost 1 (fun _ ↦ η) ≤ k) :
    ∑ i, D.charge x η i ≤ (c : ℤ) + k := by
  simp only [charge,Finset.sum_add_distrib,← Finset.sum_filter,filter_mem_eq_inter,
    univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have size : (D.quiet.card : ℤ) ≤ c := by exact_mod_cast zero_blocks D one lim
  unfold cost at h
  linarith

theorem Wings.charge_price (one : M *ᵥ (1 : Fin N → ℤ) = 0)
    (total : P *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c)
    (signs : Signs η) (i : I)
    (detect : D.value i 1 ≠ 0 → D.polarity i ⬝ᵥ D.value i x = 0 →
      η ⬝ᵥ D.value i 1 = 0 → η ⬝ᵥ D.value i x = 0 → ∀ y, Word M y → η ⬝ᵥ D.value i y = 0)
    (y) (word : Word M y) :
    η ⬝ᵥ D.value i y ≤ 18 * (c : ℤ) * D.charge x η i := by
  by_cases pos : 1 ≤ D.charge x η i
  · exact (le_abs_self _).trans ((partPrice M P D one total lim η signs i y word).trans
      (le_mul_of_one_le_right (by positivity) pos))
  have null : i ∉ D.quiet ∧ D.polarity i ⬝ᵥ D.value i x = 0 ∧
      η ⬝ᵥ D.value i 1 = 0 ∧ η ⬝ᵥ D.value i x = 0 := by
    unfold charge at pos
    have h₁ := abs_nonneg (D.polarity i ⬝ᵥ D.value i x)
    have h₂ := abs_nonneg (η ⬝ᵥ D.value i x)
    have h₃ := abs_nonneg (η ⬝ᵥ D.value i 1)
    rw [← abs_eq_zero (a := D.polarity i ⬝ᵥ D.value i x),← abs_eq_zero (a := η ⬝ᵥ D.value i 1),
      ← abs_eq_zero (a := η ⬝ᵥ D.value i x)]
    split at pos
    · omega
    exact ⟨by assumption,by omega,by omega,by omega⟩
  obtain ⟨out,a,b,d⟩ := null
  have h : η ⬝ᵥ D.value i y = 0 := by
    by_cases nz : D.value i 1 ≠ 0
    · exact detect nz a b d y word
    have emp : portion D.owner i 1 = 0 := by
      by_contra ne
      exact out (mem_filter.mpr ⟨mem_univ _,ne,not_not.mp nz⟩)
    have miss (j) : D.owner j ≠ i := by
      intro eq
      simpa [portion,eq] using congrFun emp j
    simp [value,show portion D.owner i y = 0 by ext j; simp [portion,miss]]
  simp [h,charge,out,a,b,d]

end GroupOptimization.GeneralDeltaIP.Flow
