import GeneralDeltaIP.FlowSeries.Thin

/-! # Reading a single step as an actual table entry -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem root_of_unit {v : Triple} (h : v ∈ UnitTransferOrZero) (ne : v ≠ 0) :
    ∃ a b, a ≠ b ∧ v = rootKey a b := by
  have eq : v 0 + v 1 + v 2 = 0 := h.1
  have ha := abs_le.mp (h.2 0)
  have hb := abs_le.mp (h.2 1)
  have hc := abs_le.mp (h.2 2)
  have nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! z
    exact ne (by ext i; fin_cases i <;> simp [z])
  have ex : (v 0 = 1 ∧ v 1 = -1) ∨ (v 0 = 1 ∧ v 2 = -1) ∨
      (v 1 = 1 ∧ v 0 = -1) ∨ (v 1 = 1 ∧ v 2 = -1) ∨
      (v 2 = 1 ∧ v 0 = -1) ∨ (v 2 = 1 ∧ v 1 = -1) := by omega
  rcases ex with p|p|p|p|p|p
  · refine ⟨0,1,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨0,2,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨1,0,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨1,2,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨2,0,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨2,1,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega

theorem Series.Offered.single (h : J.Ready r) (o : D.Offered) (l : I) :
    ∃ j, J.move (D.slot l) j = D.step l ∧
      (J.T (D.slot l)).c j - (J.T (D.slot l)).c (J.x (D.slot l)) ≤ D.pay l := by
  obtain ⟨w,k,_,c⟩ := o {l}
  refine ⟨w (D.slot l),by simpa [portion] using k (D.slot l),?_⟩
  simp only [sum_singleton,cost,← sum_sub_distrib] at c
  rw [← add_sum_erase _ _ (mem_univ (D.slot l))] at c
  apply le_trans _ c
  refine le_add_of_nonneg_right (sum_nonneg fun i hi ↦ ?_)
  have z := k i
  simp [portion,Ne.symm (mem_erase.mp hi).1] at z
  exact sub_nonneg.mpr (h.quoted.le i _ (sub_eq_zero.mp z))

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
