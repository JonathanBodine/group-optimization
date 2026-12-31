import GeneralDeltaChallenges.TorsoLift
import GeneralDeltaIP.Torso.Results

/-! # Expanding connected sets from the torso -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open WallGraph

theorem lift : Lift := by
  intro E V a b H A Z S inside sub connected R
  refine ⟨?_,?_,?_⟩
  · rintro x (hx | ⟨T,t,_,xt⟩)
    · exact inside (sub hx)
    exact (t.inside xt).1
  · refine Set.Subset.antisymm ?_ (fun x hx ↦ ⟨Or.inl hx,sub hx⟩)
    rintro x ⟨hx | ⟨T,t,_,xt⟩,hz⟩
    · exact hx
    exact ((t.inside xt).2 hz).elim
  intro w step
  have touch (T) (t : Region a b H A Z T) (used : uses a b H Z S T)
      (x) (hx : x ∈ T) (p) (hp : p ∈ S ∩ fringe a b H Z T) : w x = w p := by
    obtain ⟨ps,_,y,yt,edge⟩ := hp
    have tr : T ⊆ R := fun _ hy ↦ Or.inr ⟨T,t,used,hy⟩
    exact (t.tied w (fun i hi j hj ↦ step i (tr hi) j (tr hj)) x hx y yt).trans
      (step y (tr yt) p (Or.inl ps) edge)
  have road (p) (hp : p ∈ S) (q) (hq : q ∈ S) (edge : (p,q) ∈ roads a b H A Z) :
      w p = w q := by
    rcases edge.2.2.2 with adj | ⟨T,t,pf,qf⟩
    · exact step p (Or.inl hp) q (Or.inl hq) adj
    have used : uses a b H Z S T := ⟨p,⟨hp,pf⟩,q,⟨hq,qf⟩,edge.2.2.1⟩
    obtain ⟨x,hx⟩ := t.live
    exact (touch T t used x hx p ⟨hp,pf⟩).symm.trans (touch T t used x hx q ⟨hq,qf⟩)
  have same (p) (hp : p ∈ S) (q) (hq : q ∈ S) : w p = w q := by
    refine connected w ?_ p hp q hq
    rintro x hx y hy ⟨⟨i,j⟩,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact road i hx j hy h
    exact (road i hy j hx h).symm
  have link (x) (hx : x ∈ R) : ∃ p ∈ S, w x = w p := by
    rcases hx with hs | ⟨T,t,used,xt⟩
    · exact ⟨x,hs,rfl⟩
    have eq := touch T t used x xt
    obtain ⟨p,hp,_⟩ := used
    exact ⟨p,hp.1,eq p hp⟩
  intro x hx y hy
  obtain ⟨p,hp,xp⟩ := link x hx
  obtain ⟨q,hq,yq⟩ := link y hy
  exact xp.trans ((same p hp q hq).trans yq.symm)

theorem apart : Apart := by
  intro E V _ a b H A Z S U small sz uz dis
  apply Set.disjoint_left.mpr
  rintro x (xs | ⟨T,t,st,xt⟩) (xu | ⟨B,big,ub,xb⟩)
  · exact Set.disjoint_left.mp dis xs xu
  · exact (big.inside xb).2 (sz xs)
  · exact (t.inside xt).2 (uz xu)
  obtain rfl := (maximal a b H A Z).2 T B t big ⟨x,xt,xb⟩
  let F := fringe a b H Z T
  have two (W : Set V) (use : uses a b H Z W T) : 2 ≤ (W ∩ F).ncard := by
    obtain ⟨i,hi,j,hj,ne⟩ := use
    have sub : ({i,j} : Set V) ⊆ W ∩ F := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
    exact (Set.ncard_pair ne).symm.trans_le (Set.ncard_le_ncard sub)
  have bound : ((S ∩ F) ∪ (U ∩ F)).ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)).trans
      (small T t.inside t.tied)
  rw [Set.ncard_union_eq (dis.mono Set.inter_subset_left Set.inter_subset_left)] at bound
  have left := two S st
  have right := two U ub
  omega

end GroupOptimization.GeneralDeltaIP.Torso
