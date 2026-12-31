import GeneralDeltaIP.MarkTrack.Bundle

/-! # The two sides of a cut in a run of pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Layout

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}
    {i j k c : Fin 3} {I J : Set ℕ}

def slice (l : Fin m → V) (A : Fin 3 → Fin 3 → Set V) (i j k : Fin 3) (I : Set ℕ) :=
  A 1 j ∪ (A i k ∪ track l I)

theorem slice_connected (st : Stage G E d m l W R A g Z) (it : Interval m I)
    (hj : j.val < d) (hk : k.val < d) (x : g 1 j ∈ I) (y : g i k ∈ I) :
    Joined G E (slice l A i j k I) :=
  (st.joined 1 j).link ((st.joined i k).link (st.line.joined it) (st.link hk y))
    ((st.link hj x).mono Set.Subset.rfl Set.subset_union_right)

theorem slice_space (st : Stage G E d m l W R A g Z) (i j k : Fin 3) (sub : I ⊆ Z 0) :
    slice l A i j k I ⊆ R :=
  Set.union_subset (st.arms ..) (Set.union_subset (st.arms ..)
    ((track_mono l sub).trans (st.room 0)))

theorem slice_sep (st : Stage G E d m l W R A g Z) (ne : j ≠ k) (hj : j.val < d) (hk : k.val < d)
    (sep : Disjoint I J) : Disjoint (slice l A 0 j k I) (slice l A 2 k j J) := by
  simp only [slice,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨st.diff ne,st.disjoint (by simp) (.inl hk),(st.offTrack ..).symm⟩,
    ⟨st.disjoint (by simp) (.inl hj),st.diff ne.symm,(st.offTrack ..).symm⟩,
    st.offTrack ..,st.offTrack ..,st.line.disjoint sep⟩

theorem slice_bundle (st : Stage G E d m l W R A g Z) (i : Fin 3) (jc : j ≠ c) (kc : k ≠ c)
    (sep : Disjoint I J) : Disjoint (slice l A i j k I) (bundle l d A c J) := by
  refine Set.disjoint_left.mpr fun v hit hv ↦ ?_
  rcases covers hv with ⟨a,ha⟩|h <;> rcases hit with x|y|z
  · exact Set.disjoint_left.mp (st.diff jc) x ha
  · exact Set.disjoint_left.mp (st.diff kc) y ha
  · exact Set.disjoint_left.mp (st.offTrack ..) ha z
  · exact Set.disjoint_left.mp (st.offTrack ..) x h
  · exact Set.disjoint_left.mp (st.offTrack ..) y h
  exact Set.disjoint_left.mp (st.line.disjoint sep) z h

theorem grow (st : Stage G E d m l W R A g Z) {B : Set V} (hi : i ≠ 1) {b : Fin 3} (kc : b ≠ c)
    (left : Disjoint (slice l A 0 j k I) B)
    (right : Disjoint (slice l A 2 k j J) B)
    (inc : A i c ⊆ B) (sub : B ⊆ R) (joined : Joined G E B) :
    ∃ T, B ⊆ T ∧ T ⊆ R ∧ Joined G E T ∧ Disjoint (slice l A 0 j k I) T ∧
      Disjoint (slice l A 2 k j J) T ∧ LinkSets G E (A i b) T := by
  rcases st.helper i hi with tri|⟨U,ur,uj,ul,ua,uc⟩
  · exact ⟨B,Set.Subset.rfl,sub,joined,left,right,(tri b c kc).mono Set.Subset.rfl inc⟩
  refine ⟨B ∪ U,Set.subset_union_left,Set.union_subset sub ur,joined.link uj
    ((uc c).mono inc Set.Subset.rfl),?_,?_,(uc b).mono Set.Subset.rfl Set.subset_union_right⟩
  · refine Set.disjoint_union_right.mpr ⟨left,?_⟩
    exact Set.disjoint_union_left.mpr ⟨(ua ..).symm,Set.disjoint_union_left.mpr
      ⟨(ua ..).symm,(ul.mono_right (track_range ..)).symm⟩⟩
  refine Set.disjoint_union_right.mpr ⟨right,?_⟩
  exact Set.disjoint_union_left.mpr ⟨(ua ..).symm,Set.disjoint_union_left.mpr
    ⟨(ua ..).symm,(ul.mono_right (track_range ..)).symm⟩⟩

end GroupOptimization.GeneralDeltaIP.Mark.Layout
