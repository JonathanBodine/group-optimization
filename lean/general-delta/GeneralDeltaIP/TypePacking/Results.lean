import GeneralDeltaIP.RareTypes.Results
import GeneralDeltaIP.CloneWord.Results
import GeneralDeltaIP.SupportMass.Results
import GeneralDeltaIP.FlowPacking.Results

/-! # A transversal of size at most the type count times the packing limit -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain

theorem typePacking : TypePacking := by
  intro N h c k T F τ tu full col lim
  let P (S : Finset (Fin N)) := S ⊆ F ∧ ∃ x, PositiveWord T S x
  have bound : Limit P k := by
    apply limit_of_lifts lim
    rintro S ⟨hs,x,hx⟩
    exact ⟨x,⟨fun i hi ↦ hx.1 i (fun h ↦ hi (hs h)),hx.2⟩,hx.1⟩
  have move : ∀ S, P S → ∀ R ⊆ F, S.image τ ⊆ R.image τ → P R := by
    rintro S ⟨hs,x,hx⟩ R hr same
    exact ⟨hr,clone_word tu full col hs hr same hx⟩
  obtain ⟨Z,_,small,hit⟩ := typeCover τ F P bound (fun _ h ↦ h.1) move
  apply packed_of_transversal Z small
  intro x hx
  refine hit (used x) ⟨?_,x,?_,hx.2⟩
  · exact fun i hi ↦ by_contra fun h ↦ (mem_filter.mp hi).2 (hx.1 i h)
  exact fun i hi ↦ by_contra fun nz ↦ hi (mem_filter.mpr ⟨mem_univ i,nz⟩)

end GroupOptimization.GeneralDeltaIP.Packing
