import GeneralDeltaChallenges.WallGraphSpans
import GeneralDeltaIP.WallGraphSector.Results

/-! # Routing separated chords to a clique minor -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks

/-- Route two ends per request to their assigned branch sets. Every other
branch set misses the chord since it contains neither end and lies on the wall. -/
theorem manySpans_of_channel (channels : Channel) (joinAll : JoinClique) : ManySpans := by
  intro M V I _ a b X h W p x S many size spans
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Requests p) ≤ Fintype.card I by simpa [Requests] using many)
  let f : Requests p × Bool → I × Bool := Prod.map e id
  have inj : Function.Injective f := fun _ _ eq ↦
    Prod.ext (e.injective (congrArg Prod.fst eq)) (congrArg (@Prod.snd I Bool) eq)
  have clear : Clear W.d (x ∘ f) (spacing p) :=
    ⟨fun i ↦ spans.1.1 (f i), fun i j near ↦ inj (spans.1.2 (f i) (f j) near)⟩
  have enough : Fintype.card (Requests p × Bool) + Fintype.card (Fin p) ≤ widthNeed p := by
    simp [Requests, widthNeed, mul_comm, mul_assoc]
  obtain ⟨A, dis, wall, ends⟩ :=
    channels a b X h W (widthNeed p) (x ∘ f) (fun i ↦ part i.1 i.2) enough size clear
  have left (i : Requests p) : W.nodes (x (e i, false)) ∈ A i.1 := ends (i, false)
  have right (i : Requests p) : W.nodes (x (e i, true)) ∈ A i.2 := ends (i, true)
  refine joinAll a b p A (S ∘ e) (fun i ↦ (wall i).2.more (Set.subset_univ X)) dis ?_
    (fun i j ne ↦ spans.2.2 (e.injective.ne ne)) ?_
  · intro i
    obtain ⟨l, r, tied, _⟩ := spans.2.1 (e i)
    exact ⟨tied, ⟨_, l, left i⟩, ⟨_, r, right i⟩⟩
  intro i j hl hr
  apply Set.disjoint_left.mpr
  intro v chord branch
  obtain ⟨z, rfl⟩ := (wall j).1 branch
  rcases (spans.2.1 (e i)).2.2.2 z chord with rfl | rfl
  · exact Set.disjoint_left.mp (dis hl) (left i) branch
  exact Set.disjoint_left.mp (dis hr) (right i) branch

end GroupOptimization.GeneralDeltaIP.WallGraph
