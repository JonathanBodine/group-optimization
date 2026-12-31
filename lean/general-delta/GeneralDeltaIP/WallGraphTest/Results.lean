import GeneralDeltaChallenges.WallGraphTest
import GeneralDeltaIP.WallRegionPlace.Results
import GeneralDeltaIP.WallGraphRim.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Coordinates of a translated test wall, its core and its four ends -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open GroupOptimization.GeneralDeltaIP.Wall Tracks

private theorem testSites {h g i j : ℕ} {p : Site g → Site h} {l : Link g → Link h}
    (place : WallRegion.Placed i j p l) (odd : g%2 = 1) :
    Set.range p = test h i j g := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    have point := (wallPoints g).1 u
    simp only [test, Set.mem_ofPred_eq, place.column, place.level]
    simp only [Point, odd, one_ne_zero, ite_false] at point
    omega
  intro mem
  obtain ⟨u, x, y⟩ := (wallPoints g).2.1 (col v - i) (row v - j) (by
    simp only [test, Set.mem_ofPred_eq] at mem
    simp only [Point, odd, one_ne_zero, ite_false]
    omega)
  simp only [test, Set.mem_ofPred_eq] at mem
  exact ⟨u, (wallPoints h).2.2 _ _ (by rw [place.column]; omega) (by rw [place.level]; omega)⟩

/-- Internal subdivision vertices are retained precisely on links whose
two ends lie in the translated test set. -/
theorem testRange : TestRange := by
  intro M V a b X h g i j W R _ odd align
  obtain ⟨p, l, placed, nodes, _⟩ := align.copy
  rw [nodes, ← testSites placed odd]
  apply Set.Subset.antisymm
  · rintro _ ⟨u | ⟨e, k⟩, rfl⟩
    · exact ⟨.inl (p u), Set.mem_range_self _, rfl⟩
    exact ⟨.inr ⟨l e, k⟩, ⟨⟨_, (placed.left e).symm⟩, ⟨_, (placed.right e).symm⟩⟩, rfl⟩
  rintro _ ⟨u | ⟨e, k⟩, mem, rfl⟩
  · obtain ⟨v, rfl⟩ := (show u ∈ Set.range p from mem)
    exact ⟨.inl v, rfl⟩
  change lo h e ∈ Set.range p ∧ hi h e ∈ Set.range p at mem
  obtain ⟨f, rfl⟩ := (WallRegion.fill h g i j p l placed).2 e mem.1 mem.2
  exact ⟨.inr ⟨f, k⟩, rfl⟩

theorem coreAnchors : CoreAnchors := by
  intro M V a b X h g i j W R high _ align v mem
  obtain ⟨u | ⟨e, k⟩, rfl⟩ := mem.1
  · have interior : ¬ rimSite u := fun r ↦ mem.2 ⟨.inl u, r, rfl⟩
    obtain ⟨z, x, y, eq⟩ := align.sites u
    refine ⟨.inl z, ?_, eq.symm⟩
    change z ∈ centerBox h i j g
    have point := (wallPoints g).1 u
    unfold Point at point
    unfold rimSite at interior
    simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  have interior : ¬ rimLink e := fun r ↦ mem.2 ⟨.inr ⟨e, k⟩, r, rfl⟩
  obtain ⟨f, x, y, x', y', matchNodes⟩ := align.links e
  obtain ⟨t, eq⟩ := matchNodes k
  refine ⟨.inr ⟨f, t⟩, ?_, eq.symm⟩
  change lo h f ∈ centerBox h i j g ∨ hi h f ∈ centerBox h i j g
  have low := (wallPoints g).1 (lo g e)
  have up := (wallPoints g).1 (hi g e)
  unfold Point at low up
  unfold rimLink at interior
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq]
  rcases (wallSteps g _ _).mp ⟨e, rfl, rfl⟩ with hor | vert <;> omega

theorem testEnds : TestEnds := by
  intro M V a b X h g i j W R high odd align k v
  constructor
  · rintro ⟨u, ⟨x, y⟩, rfl⟩
    obtain ⟨z, cx, cy, eq⟩ := align.sites u
    exact ⟨z, eq.symm, by rw [cx, x], by rw [cy, y]⟩
  rintro ⟨z, rfl, x, y⟩
  obtain ⟨u, c, _⟩ := (corners g high odd).1 k
  obtain ⟨w, cx, cy, eq⟩ := align.sites u
  have same : w = z := (wallPoints h).2.2 _ _ (by rw [cx, c.1, x]) (by rw [cy, c.2, y])
  exact ⟨u, c, by rw [eq, same]⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
