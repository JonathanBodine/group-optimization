import GeneralDeltaChallenges.QuotientDevice
import GeneralDeltaIP.FocusPieces.Results
import GeneralDeltaIP.Binary.Projection

/-! # Zero inputs give the supported sections of the individual blocks -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Relations Block Device Focus
open scoped Classical

theorem block_iff {E : Type} (U : Space E) (S : Set E) (x : Bits E) :
    restrictCoords (ZMod 2) S x ∈ sectionSpace U S ↔ S.indicator x ∈ U := by
  rw [mem_sectionSpace]
  constructor
  · rintro ⟨y,hy,zero,same⟩
    have eq : S.indicator x = y := by
      funext e
      by_cases he : e ∈ S
      · rw [Set.indicator_of_mem he]
        exact (congrFun same ⟨e,he⟩).symm
      rw [Set.indicator_of_notMem he]
      exact (congrFun zero ⟨e,he⟩).symm
    exact eq ▸ hy
  intro hx
  refine ⟨_,hx,funext fun i ↦ Set.indicator_of_notMem i.property x,
    funext fun i ↦ Set.indicator_of_mem i.property x⟩

private theorem zero_iff {E C : Type} [Fintype E] [Fintype C] (U : Space E)
    (t : E → C) (a : Slots t) (y : Bits (E ⊕ C × Fin 2))
    (zero : marks E (C × Fin 2) y = 0) :
    y ∈ relation U t a ↔ phys E (C × Fin 2) y ∈ pieces U t := by
  rw [pieceMembership,relation,Submodule.mem_iInf]
  simp only [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.comp_apply,pair,
    zero,map_zero,sub_zero,block_iff]

theorem sections : Sections := by
  intro E C _ _ U t a
  ext x
  constructor
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact (zero_iff U t a y (LinearMap.mem_ker.mp hz)).mp hy
  intro hx
  exact ⟨Sum.elim x 0,⟨(zero_iff U t a _ rfl).mpr hx,LinearMap.mem_ker.mpr rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.QuotientDevice
