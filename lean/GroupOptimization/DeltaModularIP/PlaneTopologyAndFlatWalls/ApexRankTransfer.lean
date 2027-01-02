import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRankTransferHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ProjectionRanks

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Pair (onSet mem_onSet)
open Shared.QuotientDevice (block_iff)

variable {p b α : ℕ} {A : Central p b α} (P : Pieces A)

private theorem apexRankTransfer_aux_disjoint {Y Z : Set (Set A.R)} (hy : Y ⊆ P.family)
    (hz : Z ⊆ P.family) (hd : Disjoint Y Z) : Disjoint (⋃₀ Y) (⋃₀ Z) := by
  apply Set.disjoint_left.mpr
  intro e h k
  exact by
    obtain ⟨S,hs,hes⟩ := h
    obtain ⟨T,ht,het⟩ := k
    exact Set.disjoint_left.mp hd hs
      ((apexRankTransfer_aux_unique P (hy hs) (hz ht) hes het).symm ▸ ht)

private def apexRankTransfer_aux_kernel (Y : Set (Set A.R)) (F : Set A.R) : BinarySpace A.R where
  carrier := {x ∈ P.U | (∀ i ∈ F, x i = 0) ∧ ∀ S ∈ Y, S.indicator x ∈ P.U}
  zero_mem' := ⟨P.U.zero_mem,fun _ _ ↦ rfl,fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hf,hs⟩ ⟨hy,hg,ht⟩
    refine ⟨P.U.add_mem hx hy,fun i hi ↦ by simp [hf i hi,hg i hi],fun S h ↦ ?_⟩
    change (Shared.Relations.Splitting.restrict S) (x + y) ∈ P.U
    rw [map_add]
    exact P.U.add_mem (hs S h) (ht S h)
  smul_mem' := by
    rintro c x ⟨hx,hf,hs⟩
    refine ⟨P.U.smul_mem c hx,fun i hi ↦ by simp [hf i hi],fun S h ↦ ?_⟩
    change (Shared.Relations.Splitting.restrict S) (c • x) ∈ P.U
    rw [map_smul]
    exact P.U.smul_mem c (hs S h)

private theorem apexRankTransfer_aux_dim (Y : Set (Set A.R)) (hy : Y ⊆ P.family)
    (F : Set A.R) (hd : Disjoint F (⋃₀ Y)) :
    finrank (ZMod 2) (apexRankTransfer_aux_kernel P Y F) =
    finrank (ZMod 2) ↥(P.U ⊓ LinearMap.ker (read (ZMod 2)
      (Subtype.val : ↥(F ∪ ⋃₀ Y) → A.R))) + P.correction Y := by
  induction Y, Y.toFinite using Set.Finite.induction_on generalizing F with
  | empty =>
    have eq : apexRankTransfer_aux_kernel P ∅ F =
        P.U ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val : F → A.R)) := by
      ext x
      exact ⟨fun h ↦ ⟨h.1,LinearMap.mem_ker.mpr (funext fun i ↦ h.2.1 _ i.property)⟩,
        fun h ↦ ⟨h.1,fun i hi ↦ congrFun (LinearMap.mem_ker.mp h.2) ⟨i,hi⟩,by simp⟩⟩
    rw [eq,Set.sUnion_empty,Set.union_empty]
    simp [Pieces.correction]
  | @insert B Y hb _ ih =>
    rw [Set.sUnion_insert] at hd ⊢
    have hy' := (Set.subset_insert B Y).trans hy
    have hB := hy (Set.mem_insert B Y)
    have sep (S) (hS : S ∈ Y) : Disjoint B S :=
      Set.disjoint_left.mpr fun _ a b ↦ hb ((apexRankTransfer_aux_unique P hB (hy' hS) a b).symm ▸ hS)
    have hd' : Disjoint (F ∪ B) (⋃₀ Y) := Set.disjoint_union_left.mpr
      ⟨(Set.disjoint_union_right.mp hd).2,Set.disjoint_sUnion_right.mpr sep⟩
    specialize ih hy' (F ∪ B) hd'
    let K := apexRankTransfer_aux_kernel P Y (F ∪ B)
    let L := onSet P.U B
    have eq : apexRankTransfer_aux_kernel P (insert B Y) F = K ⊔ L := by
      apply le_antisymm
      · intro x hx
        obtain ⟨hx,hf,ht⟩ := hx
        have hu := ht B (Set.mem_insert B Y)
        refine Submodule.mem_sup.mpr ⟨x - B.indicator x,⟨P.U.sub_mem hx hu,?_,?_⟩,
          _,mem_onSet.mpr ⟨hu,Set.support_indicator_subset ..⟩,sub_add_cancel ..⟩
        · rintro i (hi|hi)
          · rw [Pi.sub_apply,Set.indicator_of_notMem
              (Set.disjoint_left.mp (Set.disjoint_union_right.mp hd).1 hi),hf i hi,sub_zero]
          rw [Pi.sub_apply,Set.indicator_of_mem hi,sub_self]
        intro S hS
        have he : S.indicator (x - B.indicator x) = S.indicator x := by
          funext i
          by_cases hi : i ∈ S
          · simp [hi,Set.disjoint_left.mp (sep S hS).symm hi]
          simp [hi]
        rw [he]
        exact ht S (Set.mem_insert_of_mem B hS)
      refine sup_le ?_ ?_
      · rintro x ⟨hx,hf,ht⟩
        refine ⟨hx,fun i hi ↦ hf i (.inl hi),?_⟩
        rintro S (rfl|hS)
        · have ha : S.indicator x = 0 := by
            funext i
            by_cases hi : i ∈ S
            · exact (Set.indicator_of_mem hi _).trans (hf i (.inr hi))
            exact Set.indicator_of_notMem hi _
          rw [ha]
          exact P.U.zero_mem
        exact ht S hS
      intro x hx
      obtain ⟨hux,hsub⟩ := mem_onSet.mp hx
      refine ⟨hux,fun i hi ↦ by_contra fun ne ↦
        Set.disjoint_left.mp hd hi (.inl (hsub ne)),?_⟩
      rintro S (rfl|hS)
      · rw [Shared.Relations.Splitting.keep hsub]
        exact hux
      have ha : S.indicator x = 0 := by
        funext i
        by_cases hi : i ∈ S
        · rw [Set.indicator_of_mem hi]
          exact by_contra fun ne ↦ Set.disjoint_left.mp (sep S hS) (hsub ne) hi
        exact Set.indicator_of_notMem hi _
      rw [ha]
      exact P.U.zero_mem
    have inter : K ⊓ L = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact funext fun i ↦ by_contra fun h ↦ h (hx.1.2.1 i (.inr ((mem_onSet.mp hx.2).2 h)))
    have rank := Submodule.finrank_sup_add_finrank_inf_eq K L
    rw [inter,finrank_bot,add_zero] at rank
    have dim : finrank (ZMod 2) L = finrank (ZMod 2) (sect P.U B) :=
      (Shared.Binary.finrank_sectionSpace_eq_finrank_inf_ker P.U B).symm
    have corr : P.correction (insert B Y) = finrank (ZMod 2) (sect P.U B) + P.correction Y := by
      unfold Pieces.correction
      have ins (Z : Set (Set A.R)) (hz : Z = insert B Y) :
          Z.toFinset = insert B Y.toFinset := by ext; simp [hz]
      rw [ins _ rfl,Finset.sum_insert (by simpa using hb)]
    rw [eq,rank,dim,corr,← Set.union_assoc]
    change finrank (ZMod 2) (apexRankTransfer_aux_kernel P Y (F ∪ B)) + _ = _
    rw [ih]
    omega

private theorem apexRankTransfer_aux_primary (Y : Set (Set A.R)) (hy : Y ⊆ P.family) :
    rankOn P.U (⋃₀ Y) = rankOn P.bar (P.exposed Y) + P.correction Y := by
  obtain ⟨χ,hχ,ex⟩ := apexDeviceCompression_aux_map P
  let r := read (ZMod 2) (Subtype.val : P.exposed Y → P.J)
  let s := read (ZMod 2) (Subtype.val : ↥(⋃₀ Y) → A.R)
  have eq : P.U ⊓ LinearMap.ker (r.comp χ) = apexRankTransfer_aux_kernel P Y ∅ := by
    ext x
    constructor
    · rintro ⟨hx,hk⟩
      refine ⟨hx,by simp,fun S hs ↦
        (apexRankTransfer_aux_zero P (ex x hx) (hy hs)).mpr ?_⟩
      intro j hj
      exact congrFun (LinearMap.mem_ker.mp hk) ⟨j,show P.piece j ∈ Y by rw [hj]; exact hs⟩
    rintro ⟨hx,_,h⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun j ↦ ?_)⟩
    exact (apexRankTransfer_aux_zero P (ex x hx) (hy j.property)).mp (h _ j.property) _ rfl
  have dim := apexRankTransfer_aux_dim P Y hy ∅ (by simp)
  rw [Set.empty_union] at dim
  have h := Shared.Binary.finrank_map_add_finrank_inf_ker P.U (r.comp χ)
  rw [eq,dim,Submodule.map_comp,← hχ] at h
  change finrank (ZMod 2) (P.U.map s) = finrank (ZMod 2) (P.bar.map r) + P.correction Y
  have hr := Shared.Binary.finrank_map_add_finrank_inf_ker P.U s
  rw [← hr] at h
  exact Nat.add_right_cancel (h.symm.trans (by ac_rfl))

private theorem apexRankTransfer_aux_add (Y Z : Set (Set A.R)) (hd : Disjoint Y Z) :
    P.correction (Y ∪ Z) = P.correction Y + P.correction Z := by
  unfold Pieces.correction
  rw [Set.toFinset_union,Finset.sum_union (Set.disjoint_toFinset.mpr hd)]

private theorem apexRankTransfer_aux_ranks (Y : Set (Set A.R)) (hy : Y ⊆ P.family) :
    rankOn P.U (⋃₀ Y) = rankOn P.bar (P.exposed Y) + P.correction Y ∧
    rankOn (dual P.U) (⋃₀ Y) + (P.exposed Y).ncard + P.correction Y =
      rankOn (dual P.bar) (P.exposed Y) + (⋃₀ Y).ncard := by
  refine ⟨apexRankTransfer_aux_primary P Y hy,?_⟩
  let Z := P.family \ Y
  have hz : Z ⊆ P.family := Set.sdiff_subset
  have hd : Disjoint Y Z := Set.disjoint_left.mpr fun _ a b ↦ b.2 a
  have all : Y ∪ Z = P.family := by unfold Z; grind
  have full : ⋃₀ P.family = Set.univ := Set.eq_univ_of_forall (apexRankTransfer_aux_cover P)
  have exp : P.exposed P.family = Set.univ := Set.eq_univ_of_forall (apexRankTransfer_aux_member P)
  have comp : ⋃₀ Z = (⋃₀ Y)ᶜ := by
    have h := Set.disjoint_left.mp (apexRankTransfer_aux_disjoint P hy hz hd)
    have h' : ⋃₀ Y ∪ ⋃₀ Z = Set.univ := by rw [← Set.sUnion_union,all,full]
    ext i
    have hi : i ∈ ⋃₀ Y ∪ ⋃₀ Z := by rw [h']; trivial
    exact ⟨fun a b ↦ h b a,fun a ↦ hi.resolve_left a⟩
  have comp' : P.exposed Z = (P.exposed Y)ᶜ := by
    ext j
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨apexRankTransfer_aux_member P j,h⟩⟩
  have total := apexRankTransfer_aux_primary P _ (Set.Subset.refl P.family)
  have corr := apexRankTransfer_aux_add P Y Z hd
  rw [all] at corr
  have univ {E : Type} [Fintype E] (V : BinarySpace E) :
      rankOn V Set.univ = finrank (ZMod 2) V :=
    Shared.Binary.finrank_copies_equiv (Equiv.Set.univ E) V
  rw [full,exp,univ,univ,corr] at total
  have opp := apexRankTransfer_aux_primary P Z hz
  rw [comp,comp'] at opp
  have u := (dualProjectionRank P.U (⋃₀ Y)).2
  have v := (dualProjectionRank P.bar (P.exposed Y)).2
  omega

private theorem apexRankTransfer_aux_cut {E : Type} [Fintype E] (U : BinarySpace E)
    {S T : Set E} (hd : Disjoint S T) :
    conn (proj U (S ∪ T)) (Subtype.val ⁻¹' S) + rankOn U (S ∪ T) =
      rankOn U S + rankOn U T := by
  have h := projectionRanks_aux_cut U (S ∪ T) S
  rw [show (S ∪ T) ∩ S = S by grind, show (S ∪ T) ∩ Sᶜ = T by
    have := Set.disjoint_left.mp hd
    grind] at h
  exact h

end

/-- Theorem 8.14, Claim 5 (Rank transfer). Under the standing assumptions
through Step 7 the primal and dual projection ranks differ by the stated
additive corrections. Disjoint families split simultaneously in the two
representations, also in the dual, and their primal connectivities agree. -/
theorem apexRankTransfer {p b α : ℕ} {A : Central p b α} (P : Pieces A) :
    (∀ Y ⊆ P.family,
      rankOn P.U (⋃₀ Y) = rankOn P.bar (P.exposed Y) + P.correction Y ∧
      rankOn (dual P.U) (⋃₀ Y) + (P.exposed Y).ncard + P.correction Y =
        rankOn (dual P.bar) (P.exposed Y) + (⋃₀ Y).ncard) ∧
    ∀ Y₁ ⊆ P.family, ∀ Y₂ ⊆ P.family, Disjoint Y₁ Y₂ →
      let D := ⋃₀ (Y₁ ∪ Y₂)
      let J := P.exposed (Y₁ ∪ Y₂)
      let S := (Subtype.val : D → A.R) ⁻¹' (⋃₀ Y₁)
      let T := (Subtype.val : J → P.J) ⁻¹' P.exposed Y₁
      (Splits (proj P.U D) S ↔ Splits (proj P.bar J) T) ∧
      (Splits (proj (dual P.U) D) S ↔ Splits (proj (dual P.bar) J) T) ∧
      conn (proj P.U D) S = conn (proj P.bar J) T := by
  refine ⟨apexRankTransfer_aux_ranks P,?_⟩
  intro Y hy Z hz hd
  have d := apexRankTransfer_aux_disjoint P hy hz hd
  have e : Disjoint (P.exposed Y) (P.exposed Z) :=
    Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp hd a b
  have union : P.exposed (Y ∪ Z) = P.exposed Y ∪ P.exposed Z := rfl
  obtain ⟨h₁,k₁⟩ := apexRankTransfer_aux_ranks P Y hy
  obtain ⟨h₂,k₂⟩ := apexRankTransfer_aux_ranks P Z hz
  obtain ⟨h,k⟩ := apexRankTransfer_aux_ranks P _ (Set.union_subset hy hz)
  rw [Set.sUnion_union,union,apexRankTransfer_aux_add P Y Z hd] at h k
  rw [Set.ncard_union_eq d,Set.ncard_union_eq e] at k
  dsimp only
  rw [Set.sUnion_union,union]
  have c := apexRankTransfer_aux_cut P.U d
  have c' := apexRankTransfer_aux_cut P.bar e
  refine ⟨?_,?_,by omega⟩
  · rw [(projectionRanks P.U ∅).2.2.1 _ _ d,(projectionRanks P.bar ∅).2.2.1 _ _ e]
    omega
  rw [(projectionRanks (dual P.U) ∅).2.2.1 _ _ d,
    (projectionRanks (dual P.bar) ∅).2.2.1 _ _ e]
  omega

end GroupOptimization.DeltaModularIP
end
