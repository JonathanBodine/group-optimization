import GeneralDeltaChallenges.AstraDefect
import GeneralDeltaIP.Paper4.Score

/-! # Splitting the defect across a projection and a section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical


open Binary Cap Saturation Module

theorem splitDistance : SplitDistance := by
  intro K E _ _ U V X _ _
  rw [add_comm]
  have z (Y : Set E) [Fintype Y] (e : Y = Xᶜᶜ) :
      codimSum (sectionSpace U Xᶜ) (sectionSpace V Xᶜ) +
      codimSum (project U Y) (project V Y) ≤ codimSum U V := by
    subst Y
    exact codimSum_section_project_le U V Xᶜ
  exact z X (compl_compl X).symm

theorem splitSection {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ))
    (V : Submodule (ZMod 2) (E → ZMod 2)) (Y : Set E)
    [Fintype Y] [Fintype ↥(Yᶜ : Set E)] :
    defect (sectionSpace L Y) (sectionSpace V Y) +
    defect (project L Yᶜ) (project V Yᶜ) ≤ defect L V := by
  let j := finrank ℚ (project L Yᶜ) - finrank (ZMod 2) (project (modTwo L) Yᶜ)
  have pay : j + Nat.log 2 (rho (project L Yᶜ)) + Nat.log 2 (rho (sectionSpace L Y)) ≤
      Nat.log 2 (rho L) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (rho_pos _).ne'))
      (Nat.pow_log_le_self 2 (rho_pos _).ne')).trans
      (rank_loss_pow_mul_rho_project_mul_section_le L Y)
  have cut := codimSum_section_project_le (modTwo L) V Y
  have sec : codimSum (modTwo (sectionSpace L Y)) (sectionSpace (modTwo L) Y) = j := by
    rw [codimSum_of_le (modTwo_sectionSpace_le L Y),finrank_modTwo,
      sectionSpace_gain_eq_project_loss]
  have proj : codimSum (modTwo (project L Yᶜ)) (project (modTwo L) Yᶜ) = j := by
    rw [codimSum_comm,codimSum_of_le (project_modTwo_le L Yᶜ),finrank_modTwo]
  have := codimSum_triangle (modTwo (sectionSpace L Y)) (sectionSpace (modTwo L) Y) (sectionSpace V Y)
  have := codimSum_triangle (modTwo (project L Yᶜ)) (project (modTwo L) Yᶜ) (project V Yᶜ)
  unfold defect
  omega

theorem splitDefect : SplitDefect := by
  intro E _ L V X _ _
  rw [add_comm]
  have z (Y : Set E) [Fintype Y] (e : Y = Xᶜᶜ) :
      defect (sectionSpace L Xᶜ) (sectionSpace V Xᶜ) +
      defect (project L Y) (project V Y) ≤ defect L V := by
    subst Y
    exact splitSection L V Xᶜ
  exact z X (compl_compl X).symm

end GroupOptimization.GeneralDeltaIP.Astra.Approx
