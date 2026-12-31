import GeneralDeltaChallenges.RingsRoute
import GeneralDeltaIP.RingsJoins.Results
import GeneralDeltaIP.ReturnPlace.Results

/-! # It suffices to find one of the two configurations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem place : Rings.Place := by
  intro find t s w h _ pos
  obtain ⟨r,get⟩ := find (scale s w t) h pos
  refine ⟨r,?_⟩
  intro E _ W display
  obtain ⟨I,fin,Z,S,step,left,right,config⟩ := get W display
  refine ⟨I,fin,Z,S,step,left,right,?_⟩
  rcases config with disk | ⟨n,big,levels⟩
  · exact site Z S s w t disk le_rfl
  apply Terrace.site Z S s w t levels
  exact (le_max_left _ _).trans big

theorem second : Rings.Second :=
  fun find ↦ Exterior.toSecond (ReturnTest.locate (place find))

theorem toMain : Rings.Main :=
  fun find ↦ ReturnTest.toMain (place find)

end GroupOptimization.GeneralDeltaIP.Rings
