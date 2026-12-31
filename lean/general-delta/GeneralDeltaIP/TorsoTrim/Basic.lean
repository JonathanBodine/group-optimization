import GeneralDeltaChallenges.Torso
import GeneralDeltaIP.WallGraphSector.Results

/-! # Reducing the retained vertex set along a small cut -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open WallGraph
open scoped Classical

theorem trimOfTrace (tr : Trace) : Trim := by
  intro E V _ a b H A Z U inside small sub few T off tied
  by_cases hit : (T ∩ U).Nonempty
  · obtain ⟨u,hu,mem⟩ := hit
    refine le_trans (Set.ncard_le_ncard ?_) few
    rintro x ⟨hx,y,hy,adj⟩
    have cover : insert x T ⊆ A := Set.insert_subset (inside hx.1) (fun _ h ↦ (off h).1)
    have path := tr a b H A Z _ cover (tied.adjoin hy adj)
    refine ⟨hx,?_⟩
    by_contra miss
    apply hx.2
    refine path.closed U (u := u) ⟨.inr hu,sub mem⟩ mem ?_ ⟨.inl rfl,hx.1⟩
    rintro v _ hv w ⟨rfl|hw,wz⟩ edge
    · exact (miss ⟨v,hv,edge⟩).elim
    exact by_contra fun h ↦ (off hw).2 ⟨wz,h⟩
  have dis : T ⊆ A \ Z := by
    intro v hv
    refine ⟨(off hv).1,fun hz ↦ (off hv).2 ⟨hz,fun h ↦ hit ⟨v,hv,h⟩⟩⟩
  refine le_trans (Set.ncard_le_ncard ?_) (small T dis tied)
  exact fun _ h ↦ ⟨h.1.1,h.2⟩

theorem reduceOfTrim (cut : Trim) : Reduce := by
  intro E V _ a b H A K sub
  let good := {Z | K ⊆ Z ∧ Z ⊆ A ∧ Small a b H A Z}
  have init : A ∈ good := by
    refine ⟨sub,Set.Subset.rfl,?_⟩
    intro T off _
    have empty : fringe a b H A T = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_,y,hy,_⟩
      exact (off hy).2 (off hy).1
    simp [empty]
  obtain ⟨Z,⟨keep,inside,small⟩,least⟩ := Set.exists_min_image good Set.ncard good.toFinite ⟨A,init⟩
  refine ⟨Z,keep,inside,small,?_⟩
  rintro U off ⟨u,hu⟩
  by_contra! low
  have sub' : U ⊆ Z := fun _ h ↦ (off h).1
  have smaller : Z \ U ⊂ Z := ⟨Set.sdiff_subset,fun h ↦ (h (sub' hu)).2 hu⟩
  apply (Set.ncard_lt_ncard smaller).not_ge
  exact least (Z \ U) ⟨fun _ h ↦ ⟨keep h,fun h' ↦ (off h').2 h⟩,
    smaller.1.trans inside,cut a b H A Z U inside small sub' (by omega)⟩

end GroupOptimization.GeneralDeltaIP.Torso
