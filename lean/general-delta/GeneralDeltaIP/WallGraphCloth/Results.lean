import GeneralDeltaChallenges.WallGraphCloth
import GeneralDeltaIP.WallGraphCore.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Retaining subdivided links by their endpoint sites -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks GroupOptimization.GeneralDeltaIP.Wall

private theorem mem_nodes {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    (W : Drawing a b X h) (m : Tracks.Mark W.d) (S : Set (Tracks.Mark W.d)) :
    W.nodes m ∈ W.nodes '' S ↔ m ∈ S := by
  constructor
  · rintro ⟨n, hn, eq⟩
    exact W.vertices eq ▸ hn
  exact fun hm ↦ ⟨m, hm, rfl⟩

theorem clothTied : ClothTied := by
  intro M V a b X h W S tied
  constructor
  · exact (liftTied W (cloth W S) S {i | lo h i ∈ S ∧ hi h i ∈ S}
      (Set.image_subset_range _ _) (fun v ↦ mem_nodes W (.inl v) _)
      (fun i j ↦ mem_nodes W (.inr ⟨i,j⟩) _) (fun _ l r ↦ ⟨l, r⟩)
      (fun _ m ↦ .inl m.1) tied).more (Set.subset_univ X)
  exact (liftTied W (pad W S) S {i | lo h i ∈ S ∨ hi h i ∈ S}
    (Set.image_subset_range _ _) (fun v ↦ mem_nodes W (.inl v) _)
    (fun i j ↦ mem_nodes W (.inr ⟨i,j⟩) _) (fun _ l _ ↦ .inl l)
    (fun _ m ↦ m) tied).more (Set.subset_univ X)

theorem anchorRead : AnchorRead := by
  intro M V a b X h W m
  constructor
  · intro v hv
    rcases m with u | ⟨i,j⟩
    · change u = v at hv
      subst v
      change far 1 u u
      unfold far within close
      omega
    change far 1 (lo h i) v
    change lo h i = v ∨ hi h i = v at hv
    have step := (wallSteps h _ _).mp ⟨i, rfl, rfl⟩
    rcases hv with rfl | rfl <;> unfold far within close <;> omega
  intro S
  unfold cloth pad
  rw [mem_nodes, mem_nodes]
  rcases m with u | ⟨i,j⟩
  · simp [anchorAt]
  change ((lo h i ∈ S ∧ hi h i ∈ S) ↔ ∀ v, lo h i = v ∨ hi h i = v → v ∈ S) ∧
    ((lo h i ∈ S ∨ hi h i ∈ S) ↔ ∃ v, (lo h i = v ∨ hi h i = v) ∧ v ∈ S)
  grind

theorem noTouch : NoTouch := by
  intro M V a b X h W S T dis
  apply Set.disjoint_left.mpr
  intro x left right
  obtain ⟨m, rfl⟩ := Set.image_subset_range _ _ left
  have anchors := (anchorRead a b X h W m).2
  obtain ⟨v, hv, vt⟩ := (anchors T).2.mp right
  exact Set.disjoint_left.mp dis ((anchors S).1.mp left v hv) vt

end GroupOptimization.GeneralDeltaIP.WallGraph
