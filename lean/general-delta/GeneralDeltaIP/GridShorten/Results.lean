import GeneralDeltaChallenges.GridShorten
import GeneralDeltaIP.GridBundle.Basic
import GeneralDeltaIP.GridDepend.Results

/-! # Retaining the surviving strands after contraction and deletion -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} {P : Set (Set E)} {J S : Set E} {U : Space E}

theorem Pieces.shorten_inj (h : Pieces P) (J : Set E) :
    Set.InjOn (fun C ↦ C \ J) {C ∈ P | ¬ C ⊆ J} := by
  rintro C ⟨c,live⟩ D ⟨d,_⟩ same
  by_contra ne
  obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
  have xd : x ∈ D \ J := (show C \ J = D \ J from same).subset ⟨xc,xj⟩
  exact Set.disjoint_left.mp (h.apart C c D d ne) xc xd.1

theorem Pieces.shortened (h : Pieces P) (J : Set E) : Pieces (shorten P J) := by
  constructor
  · rintro _ ⟨C,⟨_,live⟩,rfl⟩
    obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
    exact ⟨x,xc,xj⟩
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  exact (h.apart C c D d (fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq))).mono
    Set.sdiff_subset Set.sdiff_subset

theorem sUnion_shorten (P : Set (Set E)) (J : Set E) :
    ⋃₀ (shorten P J) = (⋃₀ P) \ J := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨_,⟨C,⟨c,_⟩,rfl⟩,xc,xj⟩
    exact ⟨⟨C,c,xc⟩,xj⟩
  rintro x ⟨⟨C,c,xc⟩,xj⟩
  exact ⟨C \ J,⟨C,⟨c,fun sub ↦ xj (sub xc)⟩,rfl⟩,xc,xj⟩

variable [Fintype E]

theorem Pieces.ncard_shorten (h : Pieces P) (J : Set E) :
    (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard := by
  rw [shorten,(h.shorten_inj J).ncard_image,add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard P {C | C ⊆ J}

theorem pinBundle : PinBundle := by
  intro E _ U P J h sub
  refine ⟨⟨h.toPieces.shortened J,?_,?_⟩,sUnion_shorten P J,h.toPieces.ncard_shorten J⟩
  · rintro S inside dep _ ⟨C,⟨c,_⟩,rfl⟩
    rw [sUnion_shorten] at inside
    have dis := Set.disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ S → x ∉ J from
      fun _ hx ↦ (inside hx).2)
    obtain ⟨D,ds,lift⟩ := dep.unpin dis
    have inc := Set.union_subset (inside.trans Set.sdiff_subset) (ds.trans sub)
    rcases h.whole _ inc lift C c with empty|full
    · left
      exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter
        Set.subset_union_left Set.sdiff_subset).trans empty.subset)
    right
    rintro x ⟨xc,xj⟩
    exact (full xc).resolve_right (fun xd ↦ xj (ds xd))
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  have diff : C ≠ D := fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq)
  have eq : (C ∪ D) \ J = (C \ J) ∪ (D \ J) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  exact (h.pair C c D d diff).pin J

theorem Dep.free_iff (dis : Disjoint S J) : Dep (free U J) S ↔ Dep U S := by
  rw [Dep,free,dual_dual]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx.1,eq⟩
  rintro ⟨x,hx,eq⟩
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,eq⟩
  funext i
  change x i = 0
  by_contra nz
  exact Set.disjoint_left.mp dis (eq.subset ⟨Set.mem_univ _,nz⟩) i.property

theorem deleteBundle : DeleteBundle := by
  intro E _ U P J h dis
  refine ⟨h.toPieces,fun S sub dep ↦ h.whole S sub ((Dep.free_iff
    (dis.mono_left sub)).mp dep),?_⟩
  intro C c D d ne
  exact (Dep.free_iff (dis.mono_left (Set.union_subset (Set.subset_sUnion_of_mem c)
    (Set.subset_sUnion_of_mem d)))).mpr (h.pair C c D d ne)

end GroupOptimization.GeneralDeltaIP.Grid
