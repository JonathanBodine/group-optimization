import GeneralDeltaChallenges.CliqueParents
import GeneralDeltaIP.CliqueEdges.Limit
import GeneralDeltaIP.CliqueUndo.Restore
import GeneralDeltaIP.MarkLink.Step

/-! # Controlling the number of marked positions in a refinement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem parentLimit : ParentLimit := by
  intro refineCells E _ U n q P b spec parents
  obtain ⟨C,M,ic,im,tag,A,W,f,le,cost,ker,four,ind,map,other⟩ := parents
  obtain ⟨J,V,ij,iv,t,B,h,refine',eq,cells⟩ := refineCells tag A f four ind map
  have exact' := ker.trans eq
  refine ⟨J,V,ij,iv,t,B,W,h,le,cost,exact',cells,?_⟩
  intro j
  rw [Nat.card_coe_set_eq]
  rcases (t ⁻¹' {j}).eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty,Set.inter_empty,Set.ncard_empty]
    exact Nat.zero_le _
  have sub : (q ⁻¹' (tag ⁻¹' {tag a}))ᶜ ⊆ (q ⁻¹' (t ⁻¹' {j}))ᶜ := by
    intro i hi h
    exact hi (refine' _ _ ((show t (q i) = j from h).trans (show t a = j from ha).symm))
  exact limitEdges U n q P spec _ b (cellOrder U W B t h b le cost exact' cells j)
    ((other _).trans_le (Mark.Linking.mono (gradient n) sub))

theorem parentRoute : ParentRoute := by
  intro triangle recover
  apply restore
  intro D b hd budget
  obtain ⟨N,step⟩ := recover D b hd budget
  refine ⟨limit b,N,Nat.one_le_iff_ne_zero.mpr (by unfold limit; positivity),?_⟩
  intro E _ U n q P large cap spec disp
  exact parentLimit triangle U n q P b spec (step U n q P large cap spec disp)

end GroupOptimization.GeneralDeltaIP.Clique
