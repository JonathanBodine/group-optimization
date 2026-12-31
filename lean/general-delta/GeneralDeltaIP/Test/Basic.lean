import GeneralDeltaChallenges.Test
import GeneralDeltaIP.Minors.Basic
import GeneralDeltaIP.Saturation.RankLoss

/-! # Consequences of the low-cut test -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation

variable {ι κ : Type} {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)}
  {S : Set ι} {w a D n : ℕ}

theorem Tested.minor (h : Tested w a L) (hm : Minor L M) : Tested w a M :=
  fun N hN => h N (hm.trans hN)

variable [Fintype ι]

/-- The binary cut can lose rank on both projections. Saturation preserves
the total dimension, so two copies of the logarithmic bound suffice. -/
theorem LowCut.order_le (h : LowCut w L S) (hD : rho L ≤ D) :
    cutOrder L S ≤ w + 2 * Nat.log 2 D := by
  rcases h with h | h
  · exact h.trans (Nat.le_add_right _ _)
  have hs := rank_loss_le_log_of_atMost (rho_le_iff.mp hD) S
  have ht := rank_loss_le_log_of_atMost (rho_le_iff.mp hD) Sᶜ
  rw [cutOrder, finrank_modTwo] at h
  rw [cutOrder]
  omega

@[simp] theorem Requirement.zero : Requirement w 0 L := by
  rw [Requirement]
  trivial

theorem Requirement.succ_iff :
    Requirement w (n + 1) L ↔ ∀ (S : Set ι) [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
      LowCut w L S → cutOrder L S = cutOrder (modTwo L) S ∧
        ((rho (project L Sᶜ) = 1 ∧ rho (sectionSpace L Sᶜ) = 1 ∧
          spectrum (project L S) = spectrum L ∧ spectrum (sectionSpace L S) = spectrum L ∧
          Requirement w n (project L S) ∧ Requirement w n (sectionSpace L S)) ∨
         (rho (project L S) = 1 ∧ rho (sectionSpace L S) = 1 ∧
          spectrum (project L Sᶜ) = spectrum L ∧ spectrum (sectionSpace L Sᶜ) = spectrum L ∧
          Requirement w n (project L Sᶜ) ∧ Requirement w n (sectionSpace L Sᶜ))) := by
  rw [Requirement]

theorem Requirement.order_eq (h : Requirement w (n + 1) L) (hS : LowCut w L S) :
    cutOrder L S = cutOrder (modTwo L) S := by
  classical
  exact ((Requirement.succ_iff.mp h) S hS).1

theorem Requirement.internalFour_modTwo (h : Requirement w (n + 1) L) (hw : 3 ≤ w)
    (hi : InternalFour L) : InternalFour (modTwo L) := by
  refine ⟨hi.1, fun S => ?_⟩
  by_cases hs : cutOrder (modTwo L) S ≤ w
  · rw [← h.order_eq (S := S) (.inr hs)]
    exact hi.2 S
  · have ht : 3 ≤ cutOrder (modTwo L) S := hw.trans (le_of_not_ge hs)
    exact ⟨(min_le_left _ _).trans (le_trans (by decide : 2 ≤ 3) ht), fun _ _ => ht⟩

theorem depthTest : DepthTest :=
  fun _ _ => ⟨fun _ _ h hm => h.minor hm, fun _ _ h hD => h.order_le hD,
    fun _ h => ⟨fun _ hs => h.order_eq hs, h.internalFour_modTwo⟩⟩

end GroupOptimization.GeneralDeltaIP
