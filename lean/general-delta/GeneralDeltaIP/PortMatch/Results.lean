import GeneralDeltaChallenges.PortRows
import GeneralDeltaIP.PortRigidity.Results
import GeneralDeltaIP.PortTriangle.Results
import GeneralDeltaIP.PortCombine.Results
import GeneralDeltaIP.PortSingle.Results
import GeneralDeltaIP.Saturation.Duality
import GeneralDeltaIP.Cap.Duality

/-! # A common signing for both spaces on each connected block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open Saturation Cap

theorem combine : Combine := combineOf stablePair

theorem simultaneous : Simultaneous := by
  intro ι _ K R U V f g k r u v m n link tri s sub
  obtain ⟨X,hx⟩ := singleMatch _ _ k u m
  obtain ⟨Y,hy⟩ := singleMatch _ _ r v n
  exact combine link tri s sub hx hy

theorem rowPair : RowPair := by
  intro ι _ Q P Q' P' f g a b c d eq eq' link tri read sub
  obtain ⟨Z,u,v⟩ := simultaneous (f := f) (g := g)
    ((rho_dual Q).trans a) ((rho_dual P).trans b)
    ((rho_dual Q').trans c) ((rho_dual P').trans d)
    (by simp only [modTwo_dual,eq]) (by simp only [modTwo_dual,eq'])
    link tri read (dual_antitone sub)
  refine ⟨Z,?_,?_⟩
  · simpa using dualMatch u
  simpa using dualMatch v

theorem layoutMatch : LayoutMatch := by
  intro ι _ r T a b Q' P' tu link c d sub bin bin'
  have tt : T.IsTotallyUnimodular := tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl
  have ta : (twin T a b).IsTotallyUnimodular := tu.submatrix id Sum.inl
  have one {m : ℕ} {B : Matrix (Fin m) ι ℤ} (h : B.IsTotallyUnimodular) :
      rho (Cap.rowSpace B) = 1 :=
    le_antisymm (rho_le_iff.mpr (tu_lift h).1) (rho_pos _)
  exact rowPair (one tt) (one ta) c d ((tu_lift tt).2.trans bin) ((tu_lift ta).2.trans bin')
    link (readTriangle T a b tu) (readPair T a b) sub

end GroupOptimization.GeneralDeltaIP.PortSign
