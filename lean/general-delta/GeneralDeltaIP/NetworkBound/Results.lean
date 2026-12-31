import GeneralDeltaIP.NetworkBound.Closure
import GeneralDeltaIP.CriticalLift.Packing
import GeneralDeltaIP.Lanes.Results
import GeneralDeltaIP.MatchExterior.Results

/-! # Many balanced terminals force many physically disjoint cyclic sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Wiring

theorem networkBound : NetworkBound := by
  intro p a
  let k := p+a+1
  obtain ⟨u,select⟩ := laneSelection k (by dsimp [k]; omega)
  obtain ⟨q,pairs⟩ := matchExterior p u
  refine ⟨q,?_⟩
  rintro V I _ _ f pack limited ⟨w,W,τ,D,sep,inner,disp,outer,switches⟩
  obtain ⟨m,M,size,X,out⟩ := pairs f pack W τ sep D disp outer switches
  obtain ⟨a',selected⟩ := select M size
  obtain ⟨Y,dis,sub,steps,only⟩ := inner a' selected.ordered
  choose S incl live using closed_group selected out sep steps
  apply Nat.not_succ_le_self (p+a)
  apply sitePacking f p a pack limited k S live
  intro i j ne
  have ds := separate selected out dis sub only (Fin.val_ne_of_ne ne)
  exact Finset.disjoint_coe.mp (Disjoint.mono (incl i) (incl j) ds)

end GroupOptimization.GeneralDeltaIP.Flow
