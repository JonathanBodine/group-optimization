import GeneralDeltaIP.MarkAssemble.Results
import GeneralDeltaIP.MarkTrack.Results
import GeneralDeltaIP.MarkRoom.Results
import GeneralDeltaIP.MarkFan.Results
import GeneralDeltaIP.MarkZones.Results
import GeneralDeltaIP.MarkNetwork.Results

/-! # Independent exteriors in a graphic or cographic network -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem makeRooms : MakeRooms := assemble tripodStep parallelStep flankedStep

theorem graphStep : GraphStep := by
  intro n hn
  obtain ⟨s,hs,plan⟩ := findZones n hn
  obtain ⟨N,find⟩ := findFan s hs
  refine ⟨N,?_⟩
  intro ι C V _ _ _ G cog e a large net
  obtain ⟨d,m,q,π,l,W,K,f,fan⟩ := find G cog e a large net
  obtain ⟨r,Z,zones⟩ := plan d m f fan.pos
  obtain ⟨R,rooms⟩ := makeRooms G cog e a q π l W K f r Z net fan zones
  exact realizeRooms G cog e a _ W R net rooms

theorem exteriors : Exteriors := viaGraphs graphStep

end GroupOptimization.GeneralDeltaIP.Mark
