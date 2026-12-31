import GeneralDeltaChallenges.TableRegion

/-! # Representatives for the clusters of a color pair -/

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open TableCluster PotentialTable

variable {W C : Type} {ok : Set W} {near : W → W → Prop} {col : W → C}
    {j : C × C} {x y : W}

theorem rep_near (color : Coloring near col) (ok : Set W) (j : C × C) (x : W) :
    near x (rep ok near col j x) := by
  unfold rep
  split
  · rename_i h
    exact h.choose_spec.2.2
  exact color.self x

theorem rep_eq_of_first (color : Coloring near col) (hy : y ∈ ok)
    (first : col y = j.1) (adj : near x y) : rep ok near col j x = y := by
  unfold rep
  split
  · rename_i h
    exact color.unique h.choose_spec.2.2 adj (h.choose_spec.2.1.trans first.symm)
  rename_i h
  exact (h ⟨y,hy,first,adj⟩).elim

theorem sameCluster : SameCluster := by
  intro W C ok near col color j x y hx hy
  constructor
  · intro eq
    have left := rep_near color ok j x
    have right := rep_near color ok j y
    rw [← eq] at right
    rcases hx.2 with a|a
    · rw [rep_eq_of_first color hx.1 a (color.self x)] at right
      exact color.swap right
    rcases hy.2 with b|b
    · rw [eq,rep_eq_of_first color hy.1 b (color.self y)] at left
      exact left
    have same := color.unique (color.swap left) (color.swap right) (a.trans b.symm)
    exact same ▸ color.self x
  intro adj
  rcases hx.2 with a|a
  · exact (rep_eq_of_first color hx.1 a (color.self x)).trans
      (rep_eq_of_first color hx.1 a (color.swap adj)).symm
  rcases hy.2 with b|b
  · exact (rep_eq_of_first color hy.1 b adj).trans
      (rep_eq_of_first color hy.1 b (color.self y)).symm
  rw [color.unique (color.self x) adj (a.trans b.symm)]

theorem clusterLayout : ClusterLayout := by
  intro F V W C own ok near col j
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨e,rfl⟩ h
    obtain ⟨_,_,_,eq⟩ := Set.mem_iUnion.mp h
    exact Sum.inr_ne_inl eq
  intro x y ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  obtain rfl := Sum.inr.inj eq
  exact ne (hu.2.symm.trans hv.2)

end GroupOptimization.GeneralDeltaIP.TableRegion
