import GeneralDeltaChallenges.FlagTangle
import GeneralDeltaIP.Descent.Basic
import GeneralDeltaIP.LinearWidth.Restrict
import GeneralDeltaIP.FlagLaws.Results

/-! # Binary splitting and the cost of a three-set cover

Separating the two projections enlarges the space by the cut order.
Separating the two sections shrinks it by the same amount. For a cover
by three regular projections, two successive projection splits suffice.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary

theorem split : Split := by
  classical
  intro ι _ B S
  constructor
  · have gap : distance B (cutSum S (project B S) (project B Sᶜ)) = cutOrder B S := by
      rw [distance_of_le (le_cutSum_project B S),finrank_cutSum,cutOrder]
    rw [add_comm _ (cutOrder B S),← gap]
    exact (regularDistance_triangle _ _).trans
      (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)
  have gap : distance B (cutSum S (sectionSpace B S) (sectionSpace B Sᶜ)) =
      cutOrder B S := by
    rw [distance_comm,distance_of_le (cutSum_sectionSpace_le B S),finrank_cutSum]
    have := finrank_sectionSpace_add_finrank_project B S
    have h := cutOrder_add_finrank_sectionSpace B Sᶜ
    rw [cutOrder_compl] at h
    omega
  rw [add_comm _ (cutOrder B S),← gap]
  exact (regularDistance_triangle _ _).trans
    (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)

private theorem nested {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {S Y : Set ι} {T : Set S} (h : Regular (project U Y))
    (inside : ∀ i : T, i.val.val ∈ Y) : Regular (project (project U S) T) := by
  let p : T → Y := fun i ↦ ⟨i.val.val,inside i⟩
  have eq : project (project U S) T = Replication.copies (project U Y) p := by
    rw [project,project,Replication.copies,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [eq]
  exact Replication.regular p h

theorem cover_cost {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {X Y Z : Set ι}
    (hx : Regular (project U X)) (hy : Regular (project U Y)) (hz : Regular (project U Z))
    (hc : X ∪ Y ∪ Z = Set.univ) :
    regularDistance U ≤ cutOrder U X + cutOrder U Y := by
  classical
  let T : Set ↥(Xᶜ) := Subtype.val ⁻¹' Y
  have left : Regular (project (project U Xᶜ) T) := nested hy fun i ↦ i.property
  have right : Regular (project (project U Xᶜ) Tᶜ) := by
    refine nested hz fun i ↦ ?_
    have mem : i.val.val ∈ X ∪ Y ∪ Z := by rw [hc]; exact Set.mem_univ _
    rcases mem with (x|y)|z
    · exact (i.val.property x).elim
    · exact (i.property y).elim
    exact z
  have first := (split U X).1
  have second := (split (project U Xᶜ) T).1
  rw [hx.zero,zero_add,add_comm] at first
  rw [left.zero,right.zero,zero_add,zero_add] at second
  exact first.trans (Nat.add_le_add_left (second.trans (cutOrder_project_le U Xᶜ Y)) _)

end GroupOptimization.GeneralDeltaIP.Flag
