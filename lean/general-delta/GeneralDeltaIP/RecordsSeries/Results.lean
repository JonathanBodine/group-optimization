import GeneralDeltaChallenges.RecordsSeries
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Appending a fresh row and three pairs beyond all earlier neighborhoods -/

namespace GroupOptimization.GeneralDeltaIP.Records

open PairRepair

theorem seriesOf (step : Next) : Series := by
  intro n h
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro I J _ _ f N B A _ _ _ _
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let L := Fin n × Fin 3 × Bool
    let H := h + n + Nat.card L * h
    obtain ⟨k,build⟩ := ih
    obtain ⟨l,nextRow⟩ := step H
    refine ⟨max k l,?_⟩
    intro I J _ _ f N B A small rows cols fail
    have high (r : ℕ) (le : r ≤ max k l) : ¬editRows f Set.univ r := by
      rintro ⟨V,rank,fit⟩
      exact fail ⟨V,rank.trans le,fit⟩
    obtain ⟨u,freshU,order⟩ := build f N B A small rows cols (high k (le_max_left _ _))
    let sites (t : L) := N ((u t.1).pair t.2.1 t.2.2)
    let ban := ⋃ t ∈ (Set.univ : Set L), sites t
    let old := Set.range (fun i ↦ (u i).row)
    have fewRows : (A ∪ old).ncard ≤ H := by
      have few : old.ncard ≤ n := by
        unfold old
        rw [← Set.image_univ]
        refine le_trans Set.ncard_image_le ?_
        rw [Set.ncard_univ,Nat.card_fin]
      exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add rows few).trans (Nat.le_add_right _ _))
    have fewCols : (B ∪ ban).ncard ≤ H := by
      have bound := Interpolation.unionBound Set.univ sites h (fun _ _ ↦ small _)
      rw [Set.ncard_univ] at bound
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (cols.trans (Nat.le_add_right h n)) bound)
    obtain ⟨v,⟨outside,inj,pairs⟩,equal⟩ := nextRow f (B ∪ ban) (A ∪ old)
      fewRows fewCols (high l (le_max_right _ _))
    have new : fresh f B A v := by
      refine ⟨fun ha ↦ outside (.inl ha),inj,?_⟩
      intro i
      obtain ⟨left,right,ne⟩ := pairs i
      exact ⟨fun hb ↦ left (.inl hb),fun hb ↦ right (.inl hb),ne⟩
    have follows (a : Fin n) : lower f N (u a) v := by
      have used : (u a).row ∈ A ∪ old := .inr ⟨a,rfl⟩
      refine ⟨?_,fun eq ↦ outside (eq ▸ used),equal _ used⟩
      intro i x j y near
      have hit : v.pair j y ∈ B ∪ ban :=
        .inr (Set.mem_iUnion₂.mpr ⟨(a,i,x),trivial,near⟩)
      cases y
      · exact (pairs j).1 hit
      · exact (pairs j).2.1 hit
    let w : Fin (n+1) → Entry I J := Fin.snoc u v
    have prev (i : Fin n) : w i.castSucc = u i := Fin.snoc_castSucc ..
    have last : w (Fin.last n) = v := Fin.snoc_last ..
    refine ⟨w,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [last]; exact new
      | cast i => rw [prev]; exact freshU i
    intro i j lt
    cases i using Fin.lastCases with
    | last => exact (lt.not_ge (Fin.le_last _)).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [prev,last]; exact follows i
      | cast j => rw [prev,prev]; exact order i j lt

end GroupOptimization.GeneralDeltaIP.Records
