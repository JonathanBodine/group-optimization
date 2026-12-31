import GeneralDeltaChallenges.DeviceLarge
import GeneralDeltaIP.DeviceRank.Results
import GeneralDeltaIP.FlagDual.Results
import GeneralDeltaIP.FlagLaws.Results

/-! # Polarity and bounded edits between compression steps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

variable [Fintype E] {g : ℕ → ℕ} {h a : ℕ}

theorem moved_mono (mono : Monotone g) (h : ℕ) : Monotone (moved g h) := by
  intro i j le
  exact Nat.add_le_add_right (Nat.add_le_add (mono (Nat.add_le_add_right le _))
    (Nat.add_le_add_right le _)) _

theorem Polarity.low (p : Polarity U W) (edit : distance W X ≤ h) (S : Set E) :
    cutOrder U S ≤ cutOrder X S + 2*h := by
  have same : cutOrder W S = cutOrder U S := by
    rcases p with rfl | rfl
    · rfl
    exact cutOrder_dual U S
  rw [← same]
  exact (cutOrder_le_add_two_mul_distance W X S).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 edit) _)

theorem Polarity.flags (p : Polarity U W) (edit : distance W X ≤ h)
    (count : nonregularity U ≤ k) : nonregularity X ≤ k+2*h := by
  have same : nonregularity W = nonregularity U := by
    rcases p with rfl | rfl
    · rfl
    exact GroupOptimization.GeneralDeltaIP.Flag.dual_eq U
  rw [distance_comm] at edit
  exact (lipschitz X W).trans (Nat.add_le_add (same.trans_le count)
    ((codimSum_le_twice_distance X W).trans (Nat.mul_le_mul_left _ edit)))

theorem Polarity.restore (p : Polarity U W) (edit : distance W X ≤ h)
    (cost : regularDistance X ≤ a) : regularDistance U ≤ h+a := by
  have same : regularDistance W = regularDistance U := by
    rcases p with rfl | rfl
    · rfl
    exact regularDistance_dual U
  exact same.symm.trans_le ((regularDistance_triangle W X).trans (Nat.add_le_add edit cost))

theorem sizeEdit : SizeEdit := by
  intro E _ U W V g h mono control p edit S
  exact ((control S).trans (mono (p.low edit S))).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem Polarity.tight (p : Polarity U W) (edit : distance W X ≤ h)
    (mono : Monotone g) (small : Tight (project U S) (g (cutOrder U S))) :
    Tight (project X S) (moved g h (cutOrder X S)) := by
  have low := p.low edit S
  have before : Tight (project W S) (g (cutOrder U S) + cutOrder U S) := by
    rcases p with rfl|rfl
    · exact small.mono (Nat.le_add_right _ _)
    exact small.opposite
  exact (before.edit ((distance_project_le W X S).trans edit)).mono
    (Nat.add_le_add_right (Nat.add_le_add (mono low) low) _)

theorem rankEdit : RankEdit := by
  intro E _ U W V g h mono control p edit S
  rcases control S with left|right
  · exact .inl (p.tight edit mono left)
  right
  rw [← cutOrder_compl U S] at right
  rw [← cutOrder_compl V S]
  convert p.tight (S := Sᶜ) edit mono (by convert right using 1) using 1

end GroupOptimization.GeneralDeltaIP.Device
