import GeneralDeltaIP.AstraDisk.DrawStack

/-! # From a rimmed incidence certificate to a deep polygonal disk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph
open scoped Classical

namespace Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}
    {L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit))} {x : F ⊕ Unit}
    {U W D : Set Sphere}

lemma drawRimmed [Fintype E] {S : Set E} {T : Space E} (h : Paper.S3.Rimmed n T S) :
    DrawnDisk n T S := by
  obtain ⟨V,F,fv,ff,m,l,G,p,e,H,c,d,q,R,X,v,r,t,rfl,rim,len,row,conn,graph,sep,
    dual,k,sizes,eq,page,rfl⟩ := h
  have sur := (label_range H e).trans graph.symm
  have tied := label_tied conn sur (label_join H row)
  obtain ⟨L,x,g,f⟩ := drawDisk (restrictWitness dual) tied
  obtain ⟨U,s⟩ := cap g f row.points (by omega)
  obtain ⟨D,j,u,w⟩ := drawStack e k sizes eq page g f s
  exact ⟨V,H ⊕ Fin (m+1),fv,inferInstance,G,labels H e,_,_,m,p,Sum.inr,_,_,_,U,D,rfl,rim,label_inj row sep,
    sur,label_join H row,tied,s,j,u,w⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
