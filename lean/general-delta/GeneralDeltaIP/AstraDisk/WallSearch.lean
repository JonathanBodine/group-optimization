import GeneralDeltaChallenges.AstraDiskSearch
import GeneralDeltaIP.AstraDisk.Packing
import GeneralDeltaIP.AstraDisk.Topological
import GraphMinor.Compute.GM13ProgramsClosed
import GraphMinor.Compute.GM13SocietyRuralProgram

/-! # Theorems 8.9 and 8.10. Word-RAM proofs from Graph Minors XIII. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open GraphMinor.Compute

/-- The multigraph search of GM XIII (9.6)–(9.7). -/
theorem timedWalls : TimedWalls := algorithm_9_7_proved

/-- Apply GM XIII (8.6) to the compass society. A cross output would
give exactly the two forbidden disjoint paths. -/
theorem timedDivision : TimedDivision := by
  obtain ⟨program,C,c,pos,words,run⟩ := algorithm_8_6_full
  refine ⟨program,C,c,pos,words,?_⟩
  rintro x s ⟨input,flat⟩
  obtain ⟨out,t,exec,time,answer⟩ := run x s input
  refine ⟨out,t,exec,time,?_⟩
  rcases answer with bad | ok
  · obtain ⟨_,_,_,_,_,_,_,cross⟩ := bad
    exact (flat ⟨_,_,cross⟩).elim
  exact ok

theorem wallSearch : WallSearch := ⟨flatSubwalls,timedWalls⟩

theorem divisionSearch : DivisionSearch := ⟨topologicalDivision,timedDivision⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
