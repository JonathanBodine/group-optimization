import GeneralDeltaChallenges.DisplayScore
import GeneralDeltaIP.Minors.Step
import GeneralDeltaIP.Cost.Cut

/-! # Paying for saturation at a cut from the normalized cap -/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Module Binary Saturation Cap
open scoped Classical

private theorem cost_zero {ι : Type} [Fintype ι] {U V : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : codimSum U V = 0) : U = V :=
  (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans_eq h))

private theorem decrease {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : Submodule ℚ (ι → ℚ)} {B : Submodule ℚ (κ → ℚ)}
    {U V : Submodule (ZMod 2) (ι → ZMod 2)} {W Z : Submodule (ZMod 2) (κ → ZMod 2)}
    {d r c : ℕ} (cap : 2 ^ d * rho B * rho A ≤ r)
    (cut : codimSum U V + codimSum W Z ≤ c)
    (left : codimSum (modTwo A) U = d) (right : codimSum (modTwo B) W = d)
    (bad : ¬ exactSide B Z) : score A V < 2*r + c := by
  have pay : d + rho B ≤ 2 ^ d * rho B := by
    have mul := Nat.mul_le_mul_right (rho B) (show d + 1 ≤ 2 ^ d from Nat.lt_two_pow_self)
    rw [Nat.succ_mul] at mul
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right d (rho_pos B)) _).trans mul
  have budget : d + (rho B - 1) + rho A ≤ r := by
    have := rho_pos B
    have add : d + (rho B - 1) + 1 ≤ 2 ^ d * rho B := by omega
    have mul := (Nat.mul_le_mul_right (rho A) add).trans cap
    rw [Nat.succ_mul] at mul
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (rho_pos A)) _).trans mul
  have near := codimSum_triangle (modTwo A) U V
  unfold score
  by_contra! h
  have := rho_pos B
  exact bad ⟨by omega,(cost_zero (show codimSum (modTwo B) W = 0 by omega)).trans
    (cost_zero (show codimSum W Z = 0 by omega))⟩

private theorem both {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) :
    (¬ exactSide (project L Xᶜ) (project W Xᶜ) →
      score (sectionSpace L X) (sectionSpace W X) < score L W) ∧
    (¬ exactSide (sectionSpace L X) (sectionSpace W X) →
      score (project L Xᶜ) (project W Xᶜ) < score L W) := by
  have cap := rank_loss_pow_mul_rho_project_mul_section_le L X
  have cut := codimSum_section_project_le (modTwo L) W X
  have sec : codimSum (modTwo (sectionSpace L X)) (sectionSpace (modTwo L) X) =
      finrank ℚ (project L Xᶜ) - finrank (ZMod 2) (project (modTwo L) Xᶜ) := by
    rw [codimSum_of_le (modTwo_sectionSpace_le L X),finrank_modTwo,
      sectionSpace_gain_eq_project_loss]
  have proj : codimSum (modTwo (project L Xᶜ)) (project (modTwo L) Xᶜ) =
      finrank ℚ (project L Xᶜ) - finrank (ZMod 2) (project (modTwo L) Xᶜ) := by
    rw [codimSum_comm,codimSum_of_le (project_modTwo_le L Xᶜ),finrank_modTwo]
  constructor
  · exact decrease cap cut sec proj
  rw [mul_right_comm] at cap
  rw [add_comm] at cut
  exact decrease cap cut proj sec

private theorem project_score {ι : Type} (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (X Y : Set ι) [h : Fintype X] {k : Fintype Y}
    (e : X = Y) : score (project L X) (project W X) = @score Y k (project L Y) (project W Y) := by
  subst Y
  rw [Subsingleton.elim h k]

private theorem exact_change {ι : Type} {h k : Fintype ι}
    {L : Submodule ℚ (ι → ℚ)} {W : Submodule (ZMod 2) (ι → ZMod 2)} :
    @exactSide ι h L W → @exactSide ι k L W := by
  rw [Subsingleton.elim h k]
  exact id

theorem drop : Drop := by
  intro ι _ L W X pin
  cases pin
  · intro bad
    simp only [fallback,Bool.false_eq_true,ite_false] at bad
    have h := (both L W Xᶜ).2 (fun h ↦ bad (exact_change h))
    refine Eq.trans_lt ?_ h
    exact project_score L W X Xᶜᶜ (compl_compl X).symm
  exact (both L W X).1

theorem widthBound : WidthBound := by
  intro ι _ L W X
  have left := rank_loss_le_log_rho L X
  have right := rank_loss_le_log_rho L Xᶜ
  have log := Nat.log_le_self 2 (rho L)
  have rat := cutOrder_add_finrank L X
  have bin := cutOrder_add_finrank (modTwo L) X
  rw [finrank_modTwo] at bin
  have near := cutOrder_le_add_two_mul_distance (modTwo L) W X
  have := distance_le_codimSum (modTwo L) W
  unfold score
  omega

end GroupOptimization.GeneralDeltaIP.DisplayTree
