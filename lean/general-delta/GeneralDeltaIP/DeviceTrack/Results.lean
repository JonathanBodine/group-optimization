import GeneralDeltaChallenges.DeviceMinor
import GeneralDeltaIP.DeviceRead.Results
import GeneralDeltaIP.Gap.Basic

/-! # Tracking the two shores through a pinned coordinate reading -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Block Relations Module Replication Function
open scoped Classical

variable {E I : Type}

theorem project_cost [Fintype I] (V : Space I) (T : Set I) :
    regularDistance V ≤ regularDistance (project V T) + Tᶜ.ncard := by
  refine (regularDistance_le_project_add_rank V T).trans (Nat.add_le_add_left ?_ _)
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simpa only [finrank_pi] using (project (dual V) Tᶜ).finrank_le

namespace Tracking

def labels (S : Set E) (l : I → E) : ↥(l ⁻¹' S) → S := fun i ↦ ⟨l i.val,i.property⟩

variable (U : Space E) (P : Set E) (l : I → E) (S : Set E)

theorem lower :
    survive (sectionSpace U S) (Subtype.val ⁻¹' P) (labels S l) ≤
      sectionSpace (survive U P l) (l ⁻¹' S) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hz
  obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp mem
  have pin : x ∈ center U P := by
    refine Wing.mem_center_iff.mpr ⟨hx,?_⟩
    intro e he
    by_cases hit : e ∈ S
    · exact off ⟨e,hit⟩ he
    exact congrFun zero ⟨e,hit⟩
  refine mem_sectionSpace.mpr ⟨_,⟨x,pin,rfl⟩,?_,rfl⟩
  exact funext fun i ↦ congrFun zero ⟨l i.val,i.property⟩

theorem upper :
    project (survive U P l) (l ⁻¹' S) ≤
      survive (project U S) (Subtype.val ⁻¹' P) (labels S l) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  exact ⟨_,Wing.mem_center_iff.mpr ⟨mem_project.mpr ⟨x,mem,rfl⟩,
    fun e he ↦ off e.val he⟩,rfl⟩

theorem between [Fintype I] {A B C D : Space I} (ab : A ≤ B) (bc : B ≤ C) (cd : C ≤ D) :
    distance B C ≤ distance A D := by
  rw [distance_of_le bc,distance_of_le (ab.trans (bc.trans cd))]
  exact (Nat.sub_le_sub_right (Submodule.finrank_mono cd) _).trans
    (Nat.sub_le_sub_left (Submodule.finrank_mono ab) _)

end Tracking

open Tracking in
theorem track : Track := by
  intro E I _ _ U P l inj dis S
  let T := l ⁻¹' S
  let V := survive U P l
  let Q : Set S := Subtype.val ⁻¹' P
  let a : T → S := labels S l
  have short : distance (survive (sectionSpace U S) Q a) (survive (project U S) Q a) ≤
      cutOrder U S := by
    rw [cutOrder_eq_distance]
    exact (distance_map_le (center (sectionSpace U S) Q) (center (project U S) Q)
      (Replication.read (ZMod 2) a)).trans (distance_inf_le _ _ _)
  have low := lower U P l S
  have high := upper U P l S
  have mid := sectionSpace_le_project V T
  constructor
  · rw [cutOrder_eq_distance]
    exact (between low mid high).trans short
  have ia : Injective a := fun _ _ he ↦ Subtype.ext (inj (congrArg Subtype.val he))
  have da : Disjoint Q (Set.range a) := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨i,rfl⟩
    exact Set.disjoint_left.mp dis he ⟨i.val,rfl⟩
  have cost := (readMinor (project U S) Q a ia da).2
  have close := (between (low.trans mid) high le_rfl).trans short
  refine (project_cost V T).trans (Nat.add_le_add_right ?_ _)
  rw [add_comm]
  exact (regularDistance_triangle _ _).trans (Nat.add_le_add close cost)

end GroupOptimization.GeneralDeltaIP.Device
