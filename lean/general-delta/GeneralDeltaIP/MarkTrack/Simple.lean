import GeneralDeltaIP.MarkTrack.Bundle

/-! # Tripods and separate slots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Layout

theorem tripodStep : TripodStep := by
  intro ι V G E d m l W R A g Z st plan
  refine ⟨A 1,fun j ↦ ⟨Set.Subset.rfl,st.arms 1 j,st.joined 1 j⟩,
    fun _ _ ne ↦ st.diff ne,.inr ⟨track l (Z 0),st.room 0,
      st.line.joined (st.interval 0),fun j ↦ (st.offTrack 1 j _).symm,?_⟩⟩
  intro j
  exact st.link (by rw [plan.1]; exact j.isLt) (plan.2 j)

theorem parallelStep : ParallelStep := by
  intro ι V G E d m l W R A g Z st plan
  let X := fun j ↦ bundle l d A j (Z j)
  have sub (i j) : A i j ⊆ X j := part ..
  refine ⟨X,fun j ↦ ⟨sub 1 j,space st j j,bundle_connected st (st.interval j)
    (fun hj i ↦ plan i j hj)⟩,fun j k ne ↦ bundle_sep st ne (st.distinct _ _ ne),?_⟩
  rcases st.helper 0 (by decide) with tri|⟨U,ur,uj,ul,ua,uc⟩
  · exact .inl fun j k ne ↦ (tri j k ne).mono (sub 0 j) (sub 0 k)
  refine .inr ⟨U,ur,uj,?_,fun j ↦ (uc j).mono (sub 0 j) Set.Subset.rfl⟩
  intro j
  refine Set.disjoint_left.mpr fun v hv hit ↦ ?_
  rcases covers hit with ⟨i,hi⟩|h
  · exact Set.disjoint_left.mp (ua i j) hv hi
  exact Set.disjoint_left.mp ul hv (track_range _ _ h)

end GroupOptimization.GeneralDeltaIP.Mark
