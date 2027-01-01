import GeneralDeltaChallenges.AstraDiskReal
import GeneralDeltaIP.AstraDisk.CollapseModel
import GeneralDeltaIP.AstraDisk.DeepDrawing

/-! # Drawing the disk or contracting the grid of the final compression -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

variable {E : Type} {m : ℕ} {W : Space E} {S : Set E}

lemma drawApex (h : Paper.S3.ConnectedLevels m W S) : Levels.DrawnApex m W S := by
  obtain ⟨n,V,fv,d,G,p,D,H,f,o,t,R,B,rfl,rfl,div,g,bound,_,rows,common,_,_,_,
    model,apex,apart⟩ := h
  have a := Levels.sky g bound div.edges rows common apart model apex
  obtain ⟨Y,sep,z⟩ := Levels.routes g a
  obtain ⟨j,u,c⟩ := Levels.collapse model
  exact ⟨n,V,fv,G,_,f,o,u,j,Y,rfl,rfl,a,bound,(z 0).shared,
    Levels.realizeModel c model apex g.tops sep z⟩

lemma Extraction.Last.realize [Fintype E] {disk : Bool} (h : Extraction.Last W disk m) : Extraction.Realized W disk m := by
  obtain ⟨I,C,fi,fc,T,t,A,n,k,g,l,c,d⟩ := h
  refine ⟨I,C,fi,fc,T,t,A,n,k,g,l,c,?_,d⟩
  cases disk
  · exact drawApex (show Paper.S3.Layered n T A ∧ Paper.S3.ConnectedLevels n T A from c).2
  exact Book.drawRimmed (show Paper.S3.Plane n T A ∧ Paper.S3.Rimmed n T A from c).2

end GroupOptimization.GeneralDeltaIP.Astra.Disk
