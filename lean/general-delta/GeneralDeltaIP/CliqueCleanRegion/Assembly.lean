import GeneralDeltaIP.CliqueBalanced.Results
import GeneralDeltaIP.CliqueStableThrough.Results

/-! # A bounded second deletion suffices in the original display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem cleanRegion_of_eliminate (elim : EliminateThrough) : CleanRegion := by
  intro D k hd hk
  obtain ⟨z,first⟩ := balancedRegion D k hd hk
  obtain ⟨w,second⟩ := elim D k hd hk
  refine ⟨z+w,?_⟩
  intro l s hs
  obtain ⟨m,hm,pick⟩ := second s hs
  obtain ⟨N,start⟩ := first l m hm
  refine ⟨N,?_⟩
  intro E M _ _ n U A W q P tag f g hn cap spec disp
  obtain ⟨Y,B,a,p,r,d,limit,region,split,clear⟩ := start U A W q P tag f g hn cap spec disp
  let _ : Nonempty E := ⟨q (onEdges a ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  let _ : Nonempty M := ⟨r ⟨0,by omega⟩⟩
  obtain ⟨Z,C,b,v,_,size,sub,reg,clean⟩ :=
    pick U A W _ P tag f _ _ p r Y B cap split region clear
  exact ⟨Y ∪ Z,C,b.trans a,p,v,d,(Set.ncard_union_le _ _).trans (Nat.add_le_add limit size),
    reg,split,clear.mono (Set.preimage_mono sub),clean⟩

end GroupOptimization.GeneralDeltaIP.Clique
