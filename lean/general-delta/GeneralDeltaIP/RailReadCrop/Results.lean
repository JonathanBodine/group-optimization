import GeneralDeltaChallenges.RailReadWeights
import GeneralDeltaIP.ReadoutMinor.Results

/-! # Retaining an injective sublist of the marked rows -/

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Function Relations SquareTest Readout

theorem crop : Crop := by
  intro J K _ _ n k P r inj bound
  apply inheritFlags _ _ _ k bound
  let A : Set (DualLabels n J) := Sum.inl '' (Set.range r)ᶜ
  let labels : DualLabels n K → DualLabels n J := Sum.map r id
  have read (x : Bits J) (y : Bits (Grid.Vertex n)) (zero : ∀ j ∉ Set.range r, x j = 0) :
      attached P (x,y) ∘ labels = attached (P ∘ r) (x ∘ r,y) := by
    funext i
    rcases i with j | e | t
    · rfl
    · rfl
    change y (rimCell t) + transpose P x t = y (rimCell t) + transpose (P ∘ r) (x ∘ r) t
    apply congrArg (y (rimCell t) + ·)
    symm
    refine Fintype.sum_of_injective r inj _ _ ?_ (fun _ ↦ rfl)
    intro j off
    rw [zero j off,zero_mul]
  refine ⟨A,labels,?_,?_⟩
  · rintro ⟨x,y⟩ pin
    exact ⟨_,read x y (fun j off ↦ pin _ ⟨j,off,rfl⟩)⟩
  · rintro ⟨x,y⟩
    let z := extend r x 0
    have zero : ∀ j ∉ Set.range r, z j = 0 := fun _ off ↦ extend_apply' _ _ _ off
    have eq : z ∘ r = x := funext fun i ↦ inj.extend_apply _ _ i
    refine ⟨(z,y),?_,?_⟩
    · rintro _ ⟨j,off,rfl⟩
      exact zero j off
    · rw [read z y zero,eq]

end GroupOptimization.GeneralDeltaIP.RailRead
