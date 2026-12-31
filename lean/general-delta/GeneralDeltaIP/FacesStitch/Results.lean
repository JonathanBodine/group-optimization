import GeneralDeltaIP.FacesStitch.Word
import GeneralDeltaIP.RuralInduct.Results
import GeneralDeltaIP.FacesStart.Results
import GeneralDeltaIP.FacesExtra.Results
import GeneralDeltaIP.FacesIsolated.Results
import GeneralDeltaIP.FacesIndex.Results
import GeneralDeltaIP.FacesAround.Results

/-! # Dual incidence from the absence of a cross -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

theorem reattach : Reattach := reattachOf positions

theorem around : Around := aroundOf ends

theorem stitch : Stitch := by
  rintro E V _ m n a b p w H e row ⟨F,fin,ne,c,d,q,old⟩
  obtain ⟨l,r,edges⟩ := build row c d q
  refine ⟨Option F,inferInstance,inferInstance,l,r,frame m q,?_,around row edges w old.around⟩
  intro z s
  rw [reattach row edges,← old.law]
  unfold cycle
  apply forall_congr'
  intro x
  rw [word_split row,rimSum]
  rw [add_assoc _ (∑ i, (x (p i.castSucc) + x (p i.succ)) * z (e i)),add_comm (∑ i, (x (p i.castSucc) + x (p i.succ)) * z (e i))]

theorem plane : Plane := by
  intro E V _ _ n a b H A p fit
  let rules : Rules a b (fun {_} H p ↦ Disk a b H p) :=
    ⟨blank a b,extra a b,turn a b,isolated a b,fun p w H e row _ ↦ stitch a b p w H e row⟩
  exact inductionRule a b (fun {_} H p ↦ Disk a b H p) rules H A p fit

end GroupOptimization.GeneralDeltaIP.Faces
