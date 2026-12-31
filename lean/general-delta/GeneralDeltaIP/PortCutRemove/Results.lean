import GeneralDeltaIP.PortCutSelect.Results
import GeneralDeltaIP.PortCutRefine.Results
import GeneralDeltaIP.TablePivots.Results
import GeneralDeltaIP.TableOne.Results
import GeneralDeltaIP.TableChart.Results

/-! # A single cut for all the exceptional coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

theorem spans [Fintype F] [Fintype V] (faith : Faithful T) : Spans T (physical F V) := by
  obtain ⟨I,inst,p,f,_,id,rfl⟩ := pivots T faith
  exact TableCluster.pivotSpan _ _ _ id (by rintro _ ⟨i,rfl⟩; exact ⟨p i,rfl⟩)

theorem remove : Remove := by
  intro F V W H _ _ T q own X Y k o faith support sep test
  obtain ⟨B,L,R,good⟩ := findCut T own X Y k (spans faith) sep test
  obtain ⟨I,inst,p,f,_,id,rfl⟩ := pivots T faith
  obtain ⟨g,t,id',ev,cost,keeps,split⟩ := refineCut own X Y k o q p f B L R id support good
  exact ⟨_,t,B,full p g id',ev,(spaceCost f g).trans cost,good.1,good.2.1,keeps,split⟩

end GroupOptimization.GeneralDeltaIP.PortCut
