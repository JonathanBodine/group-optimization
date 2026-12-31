import GeneralDeltaChallenges.RoomsRaw
import GeneralDeltaIP.WallGraphCore.Results

/-! # Expanding sets of sites along subdivided links -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

open WallGraph Wall Tracks Subdivision

theorem expand : Expand := by
  intro E V a b H h W f
  constructor
  · intro S tied
    have mem (u : Tracks.Mark W.d) : W.nodes u ∈ f S ↔ owner W.d u ∈ S := by
      constructor
      · rintro ⟨v,hv,eq⟩
        exact W.vertices eq ▸ hv
      exact fun hu ↦ ⟨u,hu,rfl⟩
    refine liftTied W _ S (lo h ⁻¹' S) (Set.image_subset_range _ _)
      (fun v ↦ mem (.inl v)) (fun i j ↦ mem (.inr ⟨i,j⟩))
      (fun _ l _ ↦ l) (fun _ l ↦ .inl l) ?_
    intro w flat
    apply tied w
    rintro u hu v hv ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact flat i hu hv
    exact (flat i hv hu).symm
  rintro S T ⟨u,hu,v,hv,i,_,edge⟩
  let j := Fin.last (W.d i)
  let x := source (lo h) W.d ⟨i,j⟩
  let y := target (hi h) W.d ⟨i,j⟩
  have first (k : Fin (W.d i + 1)) : owner W.d (source (lo h) W.d ⟨i,k⟩) = lo h i := by
    cases k using Fin.cases <;> simp [source,owner]
  have last : owner W.d y = hi h i := by simp [y,j,target,owner]
  have left {A : Set (Site h)} (ha : lo h i ∈ A) : W.nodes x ∈ f A :=
    ⟨x,show owner W.d x ∈ A by rw [show owner W.d x = lo h i from first j]; exact ha,rfl⟩
  have right {A : Set (Site h)} (ha : hi h i ∈ A) : W.nodes y ∈ f A :=
    ⟨y,show owner W.d y ∈ A from last.symm ▸ ha,rfl⟩
  have adj : Adj a b H (W.nodes x) (W.nodes y) := ⟨_,W.sub _,W.reads _⟩
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,left hu,_,right hv,adj⟩
  obtain ⟨e,he,join⟩ := adj
  exact ⟨_,right hu,_,left hv,e,he,Or.symm join⟩

end GroupOptimization.GeneralDeltaIP.Rooms
