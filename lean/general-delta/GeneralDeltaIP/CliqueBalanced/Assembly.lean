import GeneralDeltaIP.CliqueBalanced.Select
import GeneralDeltaChallenges.CliqueChooseRegion
import GeneralDeltaIP.CliqueModel.Results
import GeneralDeltaIP.CliqueExclusion.Results
import GeneralDeltaIP.CliqueBranches.Results
import GeneralDeltaIP.CliqueClearRegion.Results

/-! # The first common switching in the public display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem balancedRegion_of_selection (select : ChooseRegion) : BalancedRegion := by
  intro D k hd hk
  obtain ⟨t,_,no⟩ := exclusion D k hd
  refine ⟨3*(k*(8*t)),?_⟩
  intro l s hs
  obtain ⟨m,hm,pick⟩ := select k t s hk
  obtain ⟨N,thin⟩ := markedSurvival m l k
  refine ⟨N,?_⟩
  intro E M _ _ n U A W q P tag f g hn cap spec disp
  obtain ⟨a,visible,distinct⟩ := thin n hn U W q P tag spec disp.le disp.dist disp.marked
  obtain ⟨p,r,model⟩ :=
    pinModel A W P tag f m _ hm disp.visible disp.cells visible distinct
  let _ : Nonempty M := ⟨r ⟨0,by omega⟩⟩
  let _ : Nonempty E := ⟨q (onEdges a ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  let T := boundary A tag f
  choose σ F sys using scalarSystems U A W _ tag f g disp
  let H (β : Fin k) := arms T (offer (σ β) (F β))
  have parallel (β : Fin k) : Parallel (stars T) (H β) :=
    stars_parallel (fun i x _ ↦ ⟨σ β i x,Or.inl rfl⟩)
  obtain ⟨L,full,align⟩ := classBranches A P tag f _ p r model disp.boundary_small
  obtain ⟨Y,B,b,_,size,sub,cl,bal,safe,cut⟩ :=
    pick T Set.univ H L disp.boundary_small (fun _ ↦ Set.subset_univ _) parallel full
      (fun β ↦ no U A W _ tag f g β _ _ cap disp (sys β))
  have away (i : Fin s) (x : M) (eq : p x = p (r (b i))) : x ∉ Y :=
    fun hit ↦ safe i ((align _ _).mpr eq) ⟨x,hit,rfl⟩
  have ordinary (i : Fin s) (x : M) :
      Sum.inl x ∈ L (b i) ∩ B ↔ x ∈ publicPart B ∧ p x = p (r (b i)) :=
    and_comm.trans (and_congr_right fun _ ↦ align _ _)
  obtain ⟨v,reg⟩ := region_of_model (model.reselect b (r ∘ b) (fun _ ↦ rfl))
    disp.boundary_small hs sub cl away cut (fun _ ↦ Set.inter_subset_right) ordinary
  obtain ⟨d,split,clear⟩ := clearRegion U A W _ tag f g Y B σ F disp sub cl sys bal
  exact ⟨Y,B,b.trans a,p,v,d,size,reg,split,clear⟩

end GroupOptimization.GeneralDeltaIP.Clique
