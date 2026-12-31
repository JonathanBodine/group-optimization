import GeneralDeltaChallenges.WallGraphPatch
import GeneralDeltaIP.WallRegionPlace.Results

/-! # Coordinates and the interior of a translated patch -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Wall Tracks

theorem patchRead : PatchRead := by
  intro M V a b X h W i j g z
  constructor
  · rintro ⟨w,inside,eq⟩
    obtain rfl := W.vertices eq
    exact inside
  exact fun inside ↦ ⟨z,inside,rfl⟩

theorem coordinates : Coordinates := by
  intro M V a b X h g i j W R aligned
  have read (x y) (eq : R.nodes x = W.nodes y) :
      col (owner W.d y) = i + col (owner R.d x) ∧
      row (owner W.d y) = j + row (owner R.d x) := by
    rcases x with u|⟨e,k⟩
    · obtain ⟨v,c,r,same⟩ := aligned.sites u
      rw [W.vertices (eq.symm.trans same)]
      exact ⟨c,r⟩
    obtain ⟨f,c,r,_,_,same⟩ := aligned.links e
    obtain ⟨t,hit⟩ := same k
    rw [W.vertices (eq.symm.trans hit)]
    exact ⟨c,r⟩
  refine ⟨read,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,eq⟩ := aligned.sub (Set.mem_range_self x)
    obtain ⟨c,r⟩ := read x y eq.symm
    rw [← eq,patchRead,c,r]
    have bounds := (wallPoints g).1 (owner R.d x)
    unfold Point at bounds
    omega
  obtain ⟨p,l,placed,nodes,_⟩ := aligned.copy
  obtain ⟨sites,links⟩ := WallRegion.fill h g i j p l placed
  rintro (v|⟨e,k⟩) low high bot top <;>
    simp only [owner,Sum.elim_inl,Sum.elim_inr,id_eq] at low high bot top <;>
    rw [nodes]
  · obtain ⟨u,rfl⟩ := sites v low (by omega) bot (by omega)
    exact ⟨.inl u,rfl⟩
  have near := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
  have inside : e ∈ Set.range l := by
    apply links
    · exact sites _ low (by omega) bot (by omega)
    apply sites <;> omega
  obtain ⟨f,rfl⟩ := inside
  exact ⟨.inr ⟨f,k⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
