import GeneralDeltaChallenges.DeviceStar
import GeneralDeltaIP.Flags.Counting
import GeneralDeltaIP.WingCost.Basic

/-! # Zero columns, copied columns and transfer of nonregular layers -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Block Replication Finset
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

/-- Discarding the coordinates that vanish identically preserves regularity
in both directions, since they form a zero direct summand. -/
theorem regular_iff_project {E : Type} [Fintype E] (U : Space E) (S : Set E)
    (off : ∀ x ∈ U, ∀ i ∉ S, x i = 0) : Regular U ↔ Regular (project U S) := by
  have eq : Block.keep U S = U := by
    ext x
    rw [Wing.mem_keep_iff]
    have same (z) (hz : z ∈ U) : S.indicator z = z := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_mem hi _
      exact (Set.indicator_of_notMem hi z).trans (off _ hz i hi).symm
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [same z hz]
    exact fun hx ↦ ⟨x,hx,same x hx⟩
  exact ⟨fun h ↦ h.project S,fun h ↦ eq ▸ (show Regular (Block.keep U S) from
    h.cutSum regular_bot)⟩

theorem copyBits : CopyBits := by
  intro E M _ _ U f reg cols
  let S := {i | ∃ j, ∀ x ∈ U, f x i = x j}
  have pick (i : S) : ∃ j, ∀ x ∈ U, f x i = x j := i.property
  choose π hπ using pick
  have off : ∀ y ∈ U.map f, ∀ i ∉ S, y i = 0 := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    exact (cols i).resolve_right hi x hx
  have eq : project (U.map f) S = copies U π := by
    ext y
    rw [mem_project,mem_copies]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,funext fun i ↦ (hπ i x hx).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,funext fun i ↦ hπ i x hx⟩
  rw [regular_iff_project _ S off,eq]
  exact Replication.regular π reg

theorem paddedGrade : PaddedGrade := by
  intro E _ U A B
  have off : ∀ y ∈ padded U A B, ∀ i ∉ B \ A, y i = 0 := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    by_cases hb : i ∈ B
    · exact (Set.indicator_of_mem hb x).trans ((Wing.mem_center_iff.mp hx).2 i
        (by_contra fun ha ↦ hi ⟨hb,ha⟩))
    exact Set.indicator_of_notMem hb x
  have eq : padded U A B = Block.keep (center U A) B := by
    ext x
    rw [Wing.mem_keep_iff]
    rfl
  rw [regular_iff_project _ _ off,eq,Wing.Cost.keep_project _ Set.sdiff_subset]
  rfl

theorem flagTransfer : FlagTransfer := by
  intro E M _ _ U V t mono zero top transfer
  obtain ⟨k,F,hk,mF,zF,tF,count⟩ := nonregularity_mem V
  have sub : bad V F k ⊆ bad U (t ∘ F) k := by
    intro i hi
    obtain ⟨mem,notReg⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem,fun hr ↦ notReg ?_⟩
    exact (paddedGrade V _ _).mp (transfer _ _ (mF (Nat.le_succ i))
      ((paddedGrade U _ _).mpr hr))
  rw [← count]
  exact (card_le_card sub).trans (bad_le U hk (mono.comp mF)
    (by rw [Function.comp_apply,zF,zero]) (by rw [Function.comp_apply,tF,top]))

end GroupOptimization.GeneralDeltaIP.Device
