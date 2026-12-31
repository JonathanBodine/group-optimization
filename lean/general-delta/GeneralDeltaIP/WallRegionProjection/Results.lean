import GeneralDeltaChallenges.WallRegionProjection
import GeneralDeltaIP.WallRegionRestrict.Results
import GeneralDeltaIP.TableRecovery.Results

/-! # Reading the translated wall in a regular projection -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Replication Subdivision Wall Perimeter Patchwork
open scoped Classical

theorem projection : Projection := by
  intro F H _ r x y t D p l T q place faith
  obtain ⟨inj,_,_,_,eq⟩ := restrict r (12*t) x y D p l place
  constructor
  · intro i j same
    exact inj (Sum.inr.inj (congrArg Subtype.val same))
  have allSteps : copies (wallSpace D T) Sum.inr = paths (ZMod 2) (lo r) (hi r) D :=
    PotentialTable.projection _ _ T faith
  rw [← eq,← allSteps,copies_comp]
  exact copies_comp (wallSpace D T) Subtype.val (label D T q x y t l)

theorem regularOn : RegularOn := by
  intro F H _ r x y t D p l T q X place middle sites reg
  have sub : strip D T q x y t l ⊆ region D T q X := by
    rintro _ (⟨i,⟨P,hP,active⟩,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact .inl ⟨i,⟨P,middle hP,active⟩,rfl⟩
    exact .inr ⟨step D l i,sites ⟨_,(place.left i.1).symm⟩,rfl⟩
  let readStrip : ↥(strip D T q x y t l) → ↥(region D T q X) := Set.inclusion sub
  have regular := Replication.regular readStrip reg
  change Regular (copies (copies (wallSpace D T) Subtype.val) readStrip) at regular
  rw [copies_comp] at regular
  exact regular

end GroupOptimization.GeneralDeltaIP.WallRegion
