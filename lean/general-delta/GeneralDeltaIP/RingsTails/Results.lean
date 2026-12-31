import GeneralDeltaChallenges.RingsTails
import GeneralDeltaIP.Rings.Results
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Restricting tails and intermediate rings to the annulus -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open WallGraph Traversal Terrace

theorem tails : Tails := by
  rintro E V I a b H f D K p j graded low apart inj range ⟨g,dis,paths⟩ L
  let root (i : I) : K := ⟨p i,by rw [← range]; exact Set.mem_range_self i⟩
  have piece (i) : ∃ T ⊆ g (root i), whole (sub a L) (sub b L) T ∧
      p i ∈ T ∧ meets (ring f j) T := by
    obtain ⟨connected,start,hit,inside⟩ := paths (root i)
    have tied := (restricted a b H _).mp connected
    obtain ⟨T,part,short,first,last⟩ :=
      prefixHit a b H f graded j _ tied (p i) start (low _ (root i).property) hit
    refine ⟨T,part,(restricted a b L T).mpr ?_,first,last⟩
    refine lift a b (outerEdges a b H f j) Dᶜ T ?_ short
    intro v hv hd
    rcases inside (part hv) with eq | out
    · exact Set.disjoint_left.mp apart hd (eq.symm ▸ (root i).property)
    exact out (.inl hd)
  choose T subT good using piece
  refine ⟨T,fun i k ne ↦ ?_,good⟩
  have diff : root i ≠ root k := fun eq ↦ ne (inj (congrArg Subtype.val eq))
  exact (dis diff).mono (subT i) (subT k)

theorem inner : Inner := by
  intro E V a b H f D i j k low ik kj
  have outside {x} (h : x ∈ ring f k) : x ∈ Dᶜ := by
    intro hd
    have := low x hd
    change f x = 2*k at h
    omega
  have subB : belt a b H f k ⊆ annulus a b H f D j := by
    rintro e ⟨he,ha,hb⟩
    refine ⟨⟨he,.inl ?_⟩,outside ha,outside hb⟩
    change f (a e) = 2*k at ha
    omega
  refine ⟨subB,fun tied ↦ ?_⟩
  exact (lift a b H (ring f k) _ Set.Subset.rfl tied).more subB

end GroupOptimization.GeneralDeltaIP.Rings
