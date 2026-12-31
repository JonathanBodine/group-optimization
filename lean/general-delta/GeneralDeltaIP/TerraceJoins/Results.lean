import GeneralDeltaIP.TerraceTest.Results
import GeneralDeltaIP.TerraceLayered.Results
import GeneralDeltaIP.ReturnPlace.Basic
import GeneralDeltaIP.ExteriorLevels.Results
import GeneralDeltaIP.RepairInterface.Results

/-! # The exterior of a sufficiently deep levels presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Scenery

theorem uniform : Uniform := by
  intro k
  obtain ⟨e,m,_,price⟩ := ReturnTest.uniform k
  obtain ⟨b,applyBound⟩ := levelBound e
  let s := max (levelRows e) (levelInputs e)
  obtain ⟨w,trial⟩ := test s
  refine ⟨(2*s+1)*(2*w+2)+1,b,?_⟩
  intro E V M _ _ _ _ n G S p D H U f o t R div lv size flags
  obtain ⟨_,shift,free,_⟩ := splitResult G S p D div
  have fans := Terrace.fanned G S p H U _ o t R s w (adjust G S p H U f o t R lv) size
  let a : M := Classical.choice ‹Nonempty M›
  have small := trial (ReturnTest.pricesOf price flags) (shore G S p) a
    (applyWindows G S p _ _ s w fans (toFan G S p))
  apply applyBound (shore G S p) a shift free
  intro A base J _ q inj sub few C card
  exact small A base q inj sub (few.trans (le_max_left _ _)) C (card.trans (le_max_right _ _))

theorem joins : Joins := by
  intro k
  obtain ⟨N,b,bound⟩ := uniform k
  refine ⟨N,b,?_⟩
  rintro E _ n _ S ⟨V,_,d,G,p,D,H,U,f,o,t,R,rfl,div,lv⟩ size flags
  have fixed := bound G S p D H U f o t R div lv size flags
  obtain ⟨support,_,_,eq⟩ := splitResult G S p D div
  rw [eq]
  exact vertexJoin G.a G.b p S _ _ support (pin _ _ _ fixed)

end GroupOptimization.GeneralDeltaIP.Terrace
