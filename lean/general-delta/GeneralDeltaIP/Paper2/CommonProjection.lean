import GeneralDeltaIP.Paper2.CommonDivisor

/-! # The product bound for a coordinate cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)} [Fintype ι]

open Intersection

theorem cut (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    index L (vanishing Sᶜ) * rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  let z := finBasis ℤ (integralPoints L)
  have a := presents_rows z
  obtain ⟨B,b⟩ := exists_presentation (project L Sᶜ)
  obtain ⟨C,c⟩ := exists_presentation (sectionSpace L S)
  let e := a.cutEquiv b c
  obtain ⟨m,_,_,h⟩ := a.normalized_cut_multiple b c e (fun _ _ ↦ one_dvd _)
  refine a.rho_cut_le_of_dvd b c e fun I J ↦ ?_
  by_cases hi : normalized B I = 0
  · rw [h,hi,mul_zero,zero_mul]; exact dvd_zero _
  · rw [normalized,primitive_rows,Nat.div_one]
    exact pivot_divisor z b I _ (fun i ↦ ⟨e (.inl i),cutList_inl _ _ _ _⟩) hi

theorem coordinate : Coordinate := by
  classical
  intro ι _ L X ix _
  have b : index L (vanishing X) * rho (project L X) * rho (sectionSpace L Xᶜ) ≤ rho L := by
    suffices ∀ (T : Set ι) [Fintype T], T = X →
        index L (vanishing T) * rho (project L T) * rho (sectionSpace L Xᶜ) ≤ rho L →
        index L (vanishing X) * rho (project L X) * rho (sectionSpace L Xᶜ) ≤ rho L from
      this Xᶜᶜ (compl_compl X) (cut L Xᶜ)
    intro T inst he
    subst T
    cases Subsingleton.elim inst ix
    exact id
  refine ⟨b,?_⟩
  intro p hp
  dsimp only
  rw [projection_loss]
  have e : p ^ rank L (vanishing X) p ∣ index L (vanishing X) := divisor
  refine ⟨e,rfl,Nat.le_log_of_pow_le hp.out.one_lt ?_⟩
  have fg := (magnitudes L (vanishing X)).1
  exact (Nat.le_of_dvd (Nat.card_pos (α := G L (vanishing X))) e).trans
    (((Nat.le_mul_of_pos_right _ (rho_pos _)).trans (Nat.le_mul_of_pos_right _ (rho_pos _))).trans b)

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
