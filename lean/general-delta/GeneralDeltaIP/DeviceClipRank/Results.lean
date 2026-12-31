import GeneralDeltaChallenges.DeviceClip
import GeneralDeltaIP.DeviceRank.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Clipping a shore of small rank or corank -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Module Binary Function Relations
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem keep_rank [Fintype E] (U : Space E) (D : Set E) :
    finrank (ZMod 2) (U.map (keep D)) = finrank (ZMod 2) (project U D) := by
  have eq : U.map (keep D) = Block.keep U D := by
    ext x
    exact Wing.mem_keep_iff.symm
  rw [eq,Block.keep,finrank_cutSum,finrank_bot,add_zero]

/-- The clipped ambient space still allows each set of blocks to vary independently. -/
private theorem clipped_pieces [Fintype M] [Fintype C] (fr : Frame t s Y f)
    (A : Set M) (B : Set C) : Pieces (clipped Y f (t ⁻¹' B) A) := by
  refine ⟨C,inferInstance,s ∘ Subtype.val,?_,?_⟩
  · rintro D _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨_,fr.blocks D x hx,rfl⟩,rfl⟩,?_⟩
    have comm : keep (t ⁻¹' B) ((t ⁻¹' D).indicator x) =
        (t ⁻¹' D).indicator (keep (t ⁻¹' B) x) := by
      funext e
      change (t ⁻¹' B).indicator ((t ⁻¹' D).indicator x) e =
        (t ⁻¹' D).indicator ((t ⁻¹' B).indicator x) e
      by_cases he : t e ∈ D <;> by_cases hb : t e ∈ B <;> simp [he,hb]
    rw [comm,fr.blockMap D (keep (t ⁻¹' B) x) (fr.blocks B x hx)]
    funext i
    by_cases hi : s i.val ∈ D <;> simp [hi]
  intro c
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  have sub : Subtype.val '' ((s ∘ (Subtype.val : A → M)) ⁻¹' {c}) ⊆ s ⁻¹' {c} := by
    rintro _ ⟨i,hi,rfl⟩
    exact hi
  apply (Set.ncard_le_ncard sub).trans
  rcases fr.shape c with small|⟨e,inj,eq,_⟩
  · exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
  rw [← eq,Set.ncard_range_of_injective inj,Nat.card_fin]

theorem clipRank : ClipRank := by
  intro E M C _ _ _ t s Y f fr U real A B b tight
  let D := t ⁻¹' B
  rcases tight with low|high
  · apply Tight.near
    left
    refine (finrank_project_le _ _).trans ((Submodule.finrank_map_le _ _).trans ?_)
    rw [keep_rank]
    exact low
  refine ⟨_,clipped_pieces fr A B,?_⟩
  refine (distance_project_le _ _ A).trans ((distance_map_le _ _ f).trans ?_)
  rw [distance_of_le (Submodule.map_mono real.1),keep_rank,keep_rank]
  have upper := (project Y D).finrank_le
  rw [finrank_pi] at upper
  exact Nat.sub_le_iff_le_add.mpr (upper.trans (high.trans_eq (Nat.add_comm ..)))

end GroupOptimization.GeneralDeltaIP.Device
