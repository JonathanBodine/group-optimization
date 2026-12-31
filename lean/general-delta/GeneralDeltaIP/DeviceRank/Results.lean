import GeneralDeltaChallenges.DeviceNear
import GeneralDeltaIP.Binary.CutOrder

/-! # Rank and corank bounds under projection and edits -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Module
open scoped Classical

variable {E : Type} [Fintype E] {U V : Space E} {a b : ℕ}

theorem tight_iff : Tight U a ↔ distance U ⊥ ≤ a ∨ distance U ⊤ ≤ a := by
  rw [distance_comm U ⊥,distance_of_le bot_le,distance_of_le le_top,
    finrank_bot,Nat.sub_zero,finrank_top,finrank_pi,Nat.sub_le_iff_le_add,add_comm a]
  rfl

theorem Tight.mono (ht : Tight U a) (le : a ≤ b) : Tight U b :=
  ht.imp (fun h ↦ h.trans le) (fun h ↦ h.trans (Nat.add_le_add_left le _))

theorem Tight.near (ht : Tight U a) : Near U a := by
  have small (e : E) : (id ⁻¹' {e} : Set E).ncard ≤ 3 := by simp
  rcases tight_iff.mp ht with low|high
  · refine ⟨⊥,⟨E,inferInstance,id,?_,small⟩,low⟩
    intro S x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]
  exact ⟨⊤,⟨E,inferInstance,id,fun _ _ _ ↦ Submodule.mem_top,small⟩,high⟩

theorem Tight.dual (ht : Tight U a) : Tight (Binary.dual U) a := by
  have rank := finrank_add_finrank_dual U
  unfold Tight at *
  rcases ht with low|high
  · right
    exact rank.symm.trans_le ((Nat.add_le_add_right low _).trans_eq (Nat.add_comm ..))
  left
  rw [finrank_dual,Nat.sub_le_iff_le_add,add_comm a]
  exact high

theorem Tight.projection (ht : Tight U a) (S : Set E) : Tight (project U S) a := by
  rcases ht with low|high
  · exact .inl ((finrank_project_le U S).trans low)
  right
  have h : finrank (ZMod 2) (Binary.dual (project U S)) ≤ a := by
    rw [dual_project]
    refine (Submodule.finrank_mono (sectionSpace_le_project _ _)).trans
      ((finrank_project_le _ _).trans ?_)
    rw [finrank_dual,Nat.sub_le_iff_le_add,add_comm a]
    exact high
  exact (finrank_add_finrank_dual (project U S)).symm.trans_le (Nat.add_le_add_left h _)

theorem Tight.edit (ht : Tight U a) (d : distance U V ≤ b) : Tight V (a+b) := by
  have move (R : Space E) (near : distance U R ≤ a) : distance V R ≤ a+b := by
    rw [distance_comm] at d
    rw [add_comm]
    exact (distance_triangle V U R).trans (Nat.add_le_add d near)
  exact tight_iff.mpr ((tight_iff.mp ht).imp (move ⊥) (move ⊤))

theorem Tight.opposite {S : Set E} (ht : Tight (project U S) a) :
    Tight (project (Binary.dual U) S) (a + cutOrder U S) := by
  apply ht.dual.edit
  rw [dual_project,← cutOrder_eq_distance,cutOrder_dual]

theorem rankLaws : RankLaws := by
  intro E _ U b ht
  exact ⟨ht.near,ht.dual,ht.projection,fun _ _ d ↦ ht.edit d⟩

end GroupOptimization.GeneralDeltaIP.Device
