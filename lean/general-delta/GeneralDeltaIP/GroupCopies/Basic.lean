import GeneralDeltaChallenges.RelationReduced
import GeneralDeltaIP.GroupLaws.Basic
import GeneralDeltaIP.Replication.Read

/-! # Pins on repeated coordinates

A set of pins imposed after reading coordinates pulls back to pins at
their original positions. In particular, projecting physical labels
preserves pair generation.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block Function Replication Wing
open scoped Classical

variable {E M I J : Type}

namespace Duplicate

theorem center_read (U : Space I) (f : J → I) (S : Set J) :
    center (copies U f) S = copies (center U (f '' S)) f := by
  ext x
  rw [mem_center_iff]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,pin⟩
    refine mem_copies.mpr ⟨y,mem_center_iff.mpr ⟨hy,?_⟩,rfl⟩
    rintro _ ⟨j,hj,rfl⟩
    exact pin j hj
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hy
  exact ⟨mem_copies.mpr ⟨y,mem,rfl⟩,fun j hj ↦ pin _ ⟨j,hj,rfl⟩⟩

theorem attainable_read (U : Rel E M) (f : I → E) (D : Set I) :
    attainable (copies U (Sum.map f id)) D = attainable U (f '' D) := by
  have eq : (Sum.map f (id : M → M)) '' (Sum.inl '' D) = Sum.inl '' (f '' D) := by
    rw [Set.image_image,Set.image_image]
    rfl
  rw [attainable,center_read,eq,marks,← copies, copies_comp]
  rfl

end Duplicate

theorem PairGen.read {U : Rel E M} (h : PairGen U) (f : I → E) :
    PairGen (copies U (Sum.map f id)) := by
  intro D
  rw [Duplicate.attainable_read]
  exact h _

end GroupOptimization.GeneralDeltaIP.Relations
