import GeneralDeltaChallenges.DeviceLarge
import GeneralDeltaIP.DeviceRestore.Results
import GeneralDeltaIP.DeviceNear.Results
import GeneralDeltaIP.FlagDual.Results
import GeneralDeltaIP.FlagLipschitz.Results

/-! # Bounding a join with two large shores -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Function
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

namespace Last

variable {E : Type} [Fintype E] {U J W : Space E} {A S : Set E} {b h : ℕ}

theorem subset (near : Near (project U S) b) (sub : A ⊆ S) : Near (project U A) b := by
  let l : A → S := fun i ↦ ⟨i.val,sub i.property⟩
  have inj : Injective l := fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : S → E) eq)
  have eq : Replication.copies (project U S) l = project U A := by
    rw [Replication.copies,project,← Submodule.map_comp]
    rfl
  exact eq ▸ near.copies inj

theorem small (g : ℕ → ℕ) (mono : Monotone g) (cuts : localCuts U g)
    (left : ¬ Near (project U S) (g b)) (right : ¬ Near (project U Sᶜ) (g b))
    (ord : cutOrder U A ≤ b) (side : A ⊆ S ∨ A ⊆ Sᶜ) :
    Near (project U A) (g b) := by
  have grow {T : Set E} (h : Near (project U T) (g (cutOrder U A))) :
      Near (project U T) (g b) := by
    obtain ⟨R,p,le⟩ := h
    exact ⟨R,p,le.trans (mono ord)⟩
  rcases cuts A with ok|bad
  · exact grow ok
  exfalso
  rcases side with sub|sub
  · exact right (subset (grow bad) (Set.compl_subset_compl.mpr sub))
  apply left
  exact subset (grow bad) (fun _ mem hit ↦ sub hit mem)

theorem bound (pol : Polarity U W) (edit : distance W J ≤ h) (near : Near (project U A) b) :
    regularDistance (project J A) ≤ b + cutOrder U A + h := by
  have cost : regularDistance (project W A) ≤ b + cutOrder U A := by
    rcases pol with rfl|rfl
    · exact near.distance.trans (Nat.le_add_right _ _)
    have kept := near.dual.distance
    rw [dual_project] at kept
    have step := regularDistance_triangle (project (dual U) A) (sectionSpace (dual U) A)
    rw [distance_comm,← cutOrder_eq_distance,cutOrder_dual] at step
    exact step.trans ((Nat.add_le_add_left kept _).trans_eq (Nat.add_comm ..))
  have step := regularDistance_triangle (project J A) (project W A)
  rw [distance_comm] at step
  exact step.trans ((Nat.add_le_add ((distance_project_le W J A).trans edit) cost).trans_eq
    (Nat.add_comm ..))

end Last

theorem largeJoin : LargeJoin := by
  intro k h g mono
  let w := 2 + 2*h
  let a := g w + w + h
  obtain ⟨b,test⟩ := GroupOptimization.GeneralDeltaIP.Flag.internalBound (k+2*h) (a+6)
  refine ⟨h+b,?_⟩
  rintro E _ U flags cuts ⟨W,J,S,pol,edit,join,left,right⟩
  have same : nonregularity W = nonregularity U ∧ regularDistance W = regularDistance U := by
    rcases pol with rfl|rfl
    · exact ⟨rfl,rfl⟩
    exact ⟨dual_eq U,regularDistance_dual U⟩
  have price : nonregularity J ≤ k + 2*h := by
    have le := codimSum_le_twice_distance J W
    rw [distance_comm] at le
    exact (lipschitz J W).trans (Nat.add_le_add (same.1.trans_le flags)
      (le.trans (Nat.mul_le_mul_left _ edit)))
  rw [← same.2]
  refine (regularDistance_triangle W J).trans (Nat.add_le_add edit (test J price ?_))
  apply joinTest J S a join
  intro A low side
  have ord : cutOrder U A ≤ w := by
    have eq : cutOrder W A = cutOrder U A := by
      rcases pol with rfl|rfl
      · rfl
      exact cutOrder_dual U A
    rw [← eq]
    exact (cutOrder_le_add_two_mul_distance W J A).trans
      (Nat.add_le_add low (Nat.mul_le_mul_left _ edit))
  have near := Last.small g mono cuts left right ord side
  exact (Last.bound pol edit near).trans (Nat.add_le_add_right (Nat.add_le_add_left ord _) _)

end GroupOptimization.GeneralDeltaIP.Device
