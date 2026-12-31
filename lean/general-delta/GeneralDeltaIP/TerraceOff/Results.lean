import GeneralDeltaChallenges.TerraceEarly
import GeneralDeltaIP.TerraceBands.Results
import GeneralDeltaIP.LinkageCapacity.Results

/-! # A deep row on the far side of a small barrier -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Traversal Linkage

theorem wallOff : WallOff := by
  rintro E V _ a b H U f Y D K n route rows far ⟨P,⟨dis,cross⟩,many⟩ barrier small
  have free : ∃ S ∈ P, ¬meets K S := by
    by_contra! hit
    have bound := many.trans (capacity K P dis hit)
    omega
  obtain ⟨S,hs,miss⟩ := free
  obtain ⟨whole,⟨x,⟨xu,hx⟩,xs⟩,⟨y,hy,ys⟩⟩ := cross S hs
  have tied := (restricted a b H S).mp whole
  have gap : ¬ Set.Ioo (2*n) (3*n) ⊆ f '' K := by
    intro sub
    have bound := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
    rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Nat.card_Ioo] at bound
    omega
  obtain ⟨l,⟨lo,hi⟩,out⟩ := Set.not_subset.mp gap
  refine ⟨l,lo,hi,Set.disjoint_left.mpr ?_⟩
  have meet := intermediate a b H U f route S tied x xs xu y ys l
    (hx.trans_le lo.le) (hi.le.trans (far y hy))
  have joined := ((rows l (by omega) hi).2).merge tied meet
  have avoid (v) (hv : v ∈ slice U f l ∪ S) : v ∉ K := by
    intro vk
    rcases hv with hl | vs
    · exact out ⟨v,vk,hl.2⟩
    · exact miss ⟨v,vk,vs⟩
  intro z hz bad
  have zd := bad.resolve_right (avoid z (.inl hz))
  have sub : slice U f l ∪ S ⊆ D := by
    apply joined.closed D (.inl hz) zd
    intro u _ ud v hv edge
    exact (barrier.stop u ud v ((adjacent a b H u v).mpr edge)).resolve_right (avoid v hv)
  exact Set.disjoint_left.mp barrier.far (sub (.inr ys)) hy

end GroupOptimization.GeneralDeltaIP.Terrace
