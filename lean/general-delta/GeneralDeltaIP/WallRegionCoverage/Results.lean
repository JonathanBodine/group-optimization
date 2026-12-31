import GeneralDeltaChallenges.WallRegionFit
import GeneralDeltaIP.FringeRim.Results
import GeneralDeltaIP.WallRegionBoundary.Results
import GeneralDeltaIP.WallRegionProjection.Results
import GeneralDeltaIP.GridTransfer.Minor

/-! # A protected regular rectangle in the original labelling -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Replication Perimeter PortCut Patchwork Fringe
open scoped Classical

theorem coverage : Coverage := by
  intro E I _ _ U V Z S B e b sub safe dist eq
  rw [← eq]
  refine ⟨e.injective.comp Subtype.val_injective,⟨copies Z e.symm,?_,?_⟩,?_⟩
  · have cost := (distance_map_le (copies U e) Z (read (ZMod 2) e.symm)).trans dist
    change distance (copies (copies U e) e.symm) (copies Z e.symm) ≤ b at cost
    rwa [copies_leftInverse (π := (e : E → I)) (σ := (e.symm : I → E))
      U e.apply_symm_apply] at cost
  · have back := (Minor.refl (U := copies Z e.symm)).has.relabel e
    rw [copies_leftInverse (π := (e.symm : I → E)) (σ := (e : E → I))
      Z e.symm_apply_apply] at back
    exact back.project S
  intro A dis
  exact relabel U Z e _ _ A b dist (protects Z S B sub safe A dis)

theorem useFit : UseFit := by
  rintro F H I _ _ _ r x y t k b D p l T q o X U e size ⟨pl,middle,sites⟩
    faith even parts out patch dist reg
  have inner : Patch D T q (middleBox r x y t) o k := by
    rintro j ⟨P,hP,active⟩
    exact patch j ⟨P,middle hP,active⟩
  obtain ⟨c,rim⟩ := boundary r x y t k D p l T q o size pl (fun h ↦ out (middle h)) inner
  obtain ⟨Z,_,cost,eq,safe⟩ := oneEdit _ _ T q _ _ _ _ _ c faith even parts rim
  refine ⟨?_,regularOn r x y t D p l T q X pl middle sites reg,
    projection r x y t D p l T q pl faith⟩
  exact coverage U (wallSpace D T) Z (strip D T q x y t l) (Sum.inr '' fringe D t l) e (b+1)
    (Set.Subset.trans (Set.image_mono rim.subset) Set.subset_union_right)
    safe ((distance_triangle _ _ _).trans (Nat.add_le_add dist cost)) eq

end GroupOptimization.GeneralDeltaIP.WallRegion
