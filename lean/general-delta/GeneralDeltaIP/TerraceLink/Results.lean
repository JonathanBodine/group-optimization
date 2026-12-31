import GeneralDeltaChallenges.TerraceNetwork
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.TerraceDock.Results

/-! # Linking a separator to the surviving fan model -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Traversal Scenery Linkage Cylinder
open scoped Classical

theorem link : Link := by
  rintro E V _ n G H U f o t R D K net dis low ⟨g,apart,paths⟩
  let L := induced G.a G.b G.graph Dᶜ
  have model : Model G.a G.b L src dst R := by
    refine retain G.a G.b G.graph Dᶜ src dst R net.grid.model ?_
    intro j x hx dx
    exact (net.grid.deep j x hx).not_gt (low (.inl dx)).2
  have tied (i : K) : Tied G.a G.b H (g i) :=
    (restricted G.a G.b H _).mp (paths i).1
  have stays (i : K) : g i ⊆ Dᶜ := by
    intro x hx
    rcases (paths i).2.2.2 hx with eq | out
    · exact (show x = i.val from eq).symm ▸ Set.disjoint_right.mp dis i.property
    · exact fun dx ↦ out (.inl dx)
  have touch (i : K) : g i ∩ (⋃ j, R j) ⊆ Set.range t := by
    rintro x ⟨hx,modelx⟩
    rcases spread G.a G.b H _ (tied i) with single | incident
    · obtain ⟨z,hz,zi⟩ := (paths i).2.2.1
      exact single zi hx ▸ hz
    · exact net.grid.touch ⟨incident hx,modelx⟩
  have ready (i : K) : Tied G.a G.b L (g i) ∧ i.val ∈ g i ∧ meets (Set.range t) (g i) :=
    ⟨lift G.a G.b G.graph Dᶜ _ (stays i) ((tied i).more net.edges),
      (paths i).2.1,(paths i).2.2.1⟩
  obtain ⟨s,R',inj,larger,old,joined⟩ := dock G.a G.b L src dst R top t
    (Subtype.val : K → V) g model net.grid.tops apart ready touch
  refine ⟨L,inferInstance,Subtype.val,fun e ↦ e.property,n,R',Option.map s,?_,
    read G.a G.b L src dst R' larger,?_⟩
  · rintro (_|x) (_|y) eq
    · rfl
    · cases eq
    · cases eq
    · exact congrArg some (inj (Option.some.inj eq))
  · rintro (_|i)
    · exact old none net.grid.apex
    · exact joined i

end GroupOptimization.GeneralDeltaIP.Terrace
