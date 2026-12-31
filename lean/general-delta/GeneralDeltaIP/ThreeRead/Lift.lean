import GeneralDeltaIP.ThreeRead.Basic
import GeneralDeltaIP.ActualLift.Results

/-! # Three labels touch at most six vertices in any graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

open StarRepair

variable {N m r p h k q : ℕ}

theorem small : Small := by
  rintro N m a z L _ ⟨mem,i,j,k,rfl⟩
  refine ⟨mem,?_⟩
  let S : Finset (Fin N) := {i,j,k}
  have size : S.card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  have sub : touches a z (relation i j k) ⊆ S.image a ∪ S.image z := by
    intro v hv
    obtain ⟨_,e,h,nz⟩ := mem_filter.mp hv
    have he : e ∈ S := by
      by_contra out
      simp only [S,mem_insert,mem_singleton,not_or] at out
      exact nz (by simp [relation,out.1,out.2.1,out.2.2])
    rcases h.2 with eq|eq
    · exact mem_union_left _ (mem_image.mpr ⟨e,he,eq⟩)
    exact mem_union_right _ (mem_image.mpr ⟨e,he,eq⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans size) (card_image_le.trans size)))

theorem obtainAnswer : Obtain := by
  intro N m h k a z L cap dist
  obtain ⟨p,_,A,_,_,w⟩ := Actual.lift a z L _ cap dist (small a z L)
  exact ⟨p,A,w.simple,w.root,(detect _ _).mpr w.exactRelations,w.near,w.cap,w.packing⟩

end GroupOptimization.GeneralDeltaIP.ThreeRead
