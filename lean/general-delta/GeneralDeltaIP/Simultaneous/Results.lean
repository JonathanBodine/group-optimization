import GeneralDeltaIP.Simultaneous.Restore
import GeneralDeltaIP.SafeRequest.Results
import GeneralDeltaIP.LooseLinkage.Results

/-! # A physical representative for each of a fixed number of requests

At each step obtain more disjoint references than the sum of the
heavy-reference budgets of the remaining requests. Only the contacts
on a single light reference are lost.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}

theorem simultaneous : Simultaneous := by
  intro p z B r
  induction r with
  | zero =>
    exact ⟨1,by decide,fun _ _ _ _ _ _ _ _ _ _ _ ↦
      ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩⟩
  | succ r ih =>
    obtain ⟨k,_,prev⟩ := ih
    let q := k+z
    let n := q + p + 2*(r*B q + 1)
    refine ⟨n, by dsimp [n]; omega, ?_⟩
    intro V I inst f R b c pack light D reg disp A req
    obtain ⟨sh,entry,joins⟩ := req 0
    obtain ⟨T,sub,size,m,L,cnt,paths,dis⟩ := looseLinkage f D disp p pack _ n sh joins
    have physical : PhysicalPaths D L :=
      ⟨fun i ↦ ⟨(paths i).2.2.choose,(paths i).1,(paths i).2.1⟩,dis⟩
    have safe := safeRequest f R b c D reg T (entry.mono sub) m L paths dis
    have next (i : Fin r) : Sheet (A i.succ) ∧ Joins D (A i.succ) ((A i.succ).image mate) q :=
      ⟨(req _).1,(req _).2.2.thin (by dsimp [n]; omega)⟩
    obtain ⟨j,good⟩ := select_light light reg disp physical safe next
      (by dsimp [n] at size; omega)
    apply Samples.cons (fun i ↦ (req i).1) ((paths j).mono sub)
    apply prev f R b c pack light (spanIn D {v | v.1 ∉ used (L j)})
      (fun _ _ a ↦ reg a.1) (disp.delete _) (fun i ↦ A i.succ)
    intro i
    obtain ⟨P,left,right,small⟩ := good i
    exact ⟨(req _).1,(req _).2.1,avoidSites P left right (used (L j)) (Nat.add_le_add_left small.le k)⟩

end GroupOptimization.GeneralDeltaIP.Flow
