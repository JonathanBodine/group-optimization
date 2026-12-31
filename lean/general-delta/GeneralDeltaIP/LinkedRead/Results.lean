import GeneralDeltaChallenges.LinkedRead
import GeneralDeltaIP.ExteriorObserve.Results

/-! # Passing a table observation through a graph attachment -/

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Relations Block PairRepair Exterior Readout

theorem observeTest : Observe := by
  intro E M J I X _ _ T r g D q f obs
  refine ⟨Sum.inl '' Dᶜ, Sum.map q id, ?_, ?_⟩
  · rintro ⟨⟨b,x⟩,hx⟩ off
    have mem : Sum.elim (b ∘ q) (r x) ∈ table f := by
      rw [← obs]
      refine ⟨_,mem_cut.mpr ⟨hx,?_⟩,?_⟩
      · rintro _ ⟨e,he,rfl⟩
        exact off _ ⟨e,he,rfl⟩
      funext j
      cases j <;> rfl
    refine ⟨x,?_⟩
    funext j
    cases j with
    | inl j => exact (tableSpec f _ _).mp mem j
    | inr _ => rfl
  intro x
  have mem : Sum.elim (fun j ↦ f j ⬝ᵥ r x) (r x) ∈ observe T D q := by
    rw [obs,tableSpec]
    exact fun _ ↦ rfl
  obtain ⟨z,hz,eq⟩ := mem
  obtain ⟨zt,off⟩ := mem_cut.mp hz
  have lift : Sum.elim (phys E M z) (r x) = z := by
    funext i
    cases i with
    | inl _ => rfl
    | inr i => exact (congrFun eq (.inr i)).symm
  refine ⟨⟨(phys E M z,x),show Sum.elim (phys E M z) (r x) ∈ T from lift.symm ▸ zt⟩,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    exact off _ ⟨e,he,rfl⟩
  funext j
  cases j with
  | inl j => exact congrFun eq (.inl j)
  | inr _ => rfl

end GroupOptimization.GeneralDeltaIP.LinkedTest
