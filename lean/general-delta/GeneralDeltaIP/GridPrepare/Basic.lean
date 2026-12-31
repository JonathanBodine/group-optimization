import GeneralDeltaChallenges.GridPrepare
import GeneralDeltaIP.GridPrune.Results
import GeneralDeltaIP.GridShorten.Results

/-! # Updating the sets of pinned and deleted positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y J D F : Set E} {P : Set (Set E)} {t : ℕ}

theorem cleared_empty (U : Space E) : cleared U ∅ ∅ = U := by
  have z (V : Space E) : center V ∅ = V := by
    ext x
    simp [Wing.mem_center_iff]
  rw [cleared,free,Set.empty_union,z,z,dual_dual]

theorem cleared_pin (laws : ClearLaws) (U : Space E) (off : Disjoint F (J ∪ D)) (S : Set E) :
    cutOrder (cleared U (J ∪ F) D) S = cutOrder (center (cleared U J D) F) S := by
  have eq : cleared U (J ∪ F) D = cleared U (J ∪ F) (J ∪ D) := by
    unfold cleared
    rw [← Set.union_assoc (J ∪ F) J D,
      Set.union_eq_self_of_subset_right Set.subset_union_left]
  rw [eq,(laws U (J ∪ F) (J ∪ D)).2.1,cleared,(laws (center U J) F (J ∪ D)).1 off,
    center_union]

theorem LinkedBundle.shorten_at (net : LinkedBundle U X Y P t)
    (pins : J ⊆ ⋃₀ P) (delete : D ⊆ ordinary X Y P)
    (link : Connects (cleared U J D) X Y t) :
    LinkedBundle (cleared U J D) X Y (shorten P J) t := by
  obtain ⟨b,labels,_⟩ := pinBundle U P J net.bundle pins
  have dis : Disjoint (⋃₀ (shorten P J)) (J ∪ D) := by
    rw [labels]
    exact Set.disjoint_left.mpr fun _ hx h ↦ h.elim hx.2
      (fun hd ↦ delete hd (.inr hx.1))
  refine ⟨net.sep,net.left,net.right,link,deleteBundle _ _ _ b dis,?_⟩
  rw [labels]
  exact net.off.mono_right Set.sdiff_subset

end GroupOptimization.GeneralDeltaIP.Grid
