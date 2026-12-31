import GeneralDeltaIP.CliqueFolded.Witness
import GeneralDeltaIP.CliqueGains.Results
import GeneralDeltaIP.CliqueCleanRegion.Results
import GeneralDeltaIP.CliqueFoldFocus.Results
import GeneralDeltaIP.CliqueVisible.Results
import GeneralDeltaIP.CliqueOldCenters.Results
import GeneralDeltaIP.CliqueTransfer.Results
import GeneralDeltaIP.CliqueFoldList.Basic

/-! # Folding a clean region with a specified subclique -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Binary Signed
open scoped Classical

theorem folding : Folding := by
  intro D k hd hk
  obtain ⟨z,clean⟩ := cleanRegion D k hd hk
  refine ⟨z,?_⟩
  intro l s hs
  obtain ⟨N,select⟩ := clean l s hs
  refine ⟨N,?_⟩
  intro E _ n U q P big cap spec display
  obtain ⟨M,finite,tag,A,W,f,g,split⟩ := splitCost U _ k l display
  obtain ⟨Y,B,a,p,r,d,size,region,disp,clear,through⟩ :=
    select U A W q P tag f g big cap spec split
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let X := fold A f O
  let T := boundary A tag f
  let h := g + d.comp f
  obtain ⟨t,pieces⟩ : ∃ t, Pieces X t := splitComponents X
  have focus := foldFocus A tag t f Y B disp.cells.1 pieces region.inside region.closed
  have dis : Disjoint R Y :=
    Set.disjoint_left.mpr fun x hx hy ↦ region.inside hx ⟨x,hy,rfl⟩
  have vis := visibleComponents U A W _ tag t f h R Y disp dis clear through pieces focus
  have off : Disjoint R O := Set.disjoint_left.mpr fun _ hx out ↦ out (.inl hx)
  have rep := oldCenters U A W _ tag t f h R O disp off pieces focus
  obtain ⟨L,full,sub,align⟩ := region.model
  let K := fun i ↦ L i ∩ trimPart T B
  have roots (i) : Sum.inl (r i) ∈ L i := (align _ _).mpr ⟨region.reps i,rfl⟩
  have inner := innerModel T Y B L region.inside region.closed full sub
    (fun i ↦ ⟨_,roots i⟩)
  obtain ⟨J,model,ordinary⟩ := transferBranches _ _ K rep inner
    (fun i ↦ ⟨r i,roots i,region.reps i,trivial⟩)
  have duality : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker h := by
    rw [show X = fold A f O from rfl,FoldList.kernels,← disp.visible]
    exact disp.extra
  have labels := foldWitness A P tag f _ p r O region.classes
    (fun i ↦ Set.disjoint_left.mp off (region.reps i))
  refine ⟨M,finite,X,t,f,h,R,Y,a,p,r,J,size,duality,vis,labels,region.away,region.reps,model,?_⟩
  intro i x
  rw [ordinary]
  exact ⟨fun hit ↦ (align i x).mp hit.1,fun pair ↦ ⟨(align i x).mpr pair,pair.1,trivial⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique
