import GeneralDeltaIP.CliqueInner.Basic
import GeneralDeltaIP.SignedClosed.Results
import GeneralDeltaIP.SignedColor.Results

/-! # Restricting a clique model and composing two path closures -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Signed

theorem innerModel : InnerModel := by
  intro M C n T Y B L sub closed full inside ordinary
  obtain ⟨trim,edge⟩ := innerClosure T Y B sub closed
  have hit (i) : (L i ∩ trimPart T B).Nonempty := by
    obtain ⟨x,hx⟩ := ordinary i
    exact ⟨_,hx,inside i hx,trivial⟩
  obtain ⟨active,apart,tree,link⟩ := closedModel _ L _ _ full trim
    (fun i ↦ (inside i).trans sub) hit
  refine ⟨active,apart,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨a,S,small,path⟩ := tree i x hx y hy
    exact ⟨a,S,small,path.transfer (fun u hu v hv ↦ edge u (small hu).2 v (small hv).2)⟩
  intro i j ne
  obtain ⟨a,x,hx,y,hy,adj⟩ := link i j ne
  exact ⟨a,x,hx,y,hy,edge x hx.2 y hy.2 a adj⟩

theorem nestedClosure : NestedClosure := by
  intro M C T Y Z B D sub closed inner
  obtain ⟨trim,edge⟩ := innerClosure T Y B sub closed
  intro x hx y hy a S path keep
  have left : S ⊆ retained Y := fun _ hs ⟨v,hv,eq⟩ ↦ keep hs ⟨v,.inl hv,eq⟩
  have right : S ⊆ retained Z := fun _ hs ⟨v,hv,eq⟩ ↦ keep hs ⟨v,.inr hv,eq⟩
  have small := trim x hx.1 y hy.1 a S path left
  exact Set.subset_inter small (inner x hx.2 y hy.2 a S
    (path.transfer (fun u hu v hv ↦ edge u (small hu) v (small hv))) right)

end GroupOptimization.GeneralDeltaIP.Clique
