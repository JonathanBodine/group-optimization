import GeneralDeltaIP.AstraDisk.RemoteTrials
import GeneralDeltaIP.AstraDisk.PickSquare
import GeneralDeltaIP.RationalWallFull.Results

/-! # The proportional regular square with fixed physical coefficient space -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

open Patchwork

lemma regularSquare {d p : ℕ} (hd : 2 ≤ d) (hp : 5 ≤ p) : RegularSquare d p b a := by
  obtain ⟨h,trial⟩ := RationalWall.short d p b hd hp
  let budget := b+(joint a h+1)
  let m := 2 * (2*d + 2*budget) + 1
  let Z := 2 * units a m
  let c := factor a h
  have hc : 0 < c := by unfold c factor scale; positivity
  have hz : 0 < Z := by unfold Z units; positivity
  refine ⟨budget,max 10 (c*Z),c*Z,Nat.mul_pos hc hz,?_⟩
  intro F H _ _ r tall D L T hyp faith ev cost q B few loc
  have big : c*Z ≤ r := (le_max_right ..).trans tall
  have ten : 10 ≤ r := (le_max_left ..).trans tall
  obtain ⟨T',z,o,x,y,n,faith',ev',change,dist,tags,long,clear,g⟩ :=
    select faith few loc (trial r ten D L T hyp faith ev cost) ten
      ((Nat.le_mul_of_pos_right c hz).trans big)
  have price : distance (modTwo L) (wallSpace D T') ≤ budget :=
    (distance_triangle _ _ _).trans (Nat.add_le_add cost ((stability _ _ T T').trans dist))
  have room' : Z ≤ n := Nat.le_of_mul_le_mul_left (big.trans long) hc
  have estimate := RationalWall.flags L _ d _ hyp.1 price
  have limit : 2 * Flag.nonregularity (wallSpace D T') < m := by unfold m; omega
  obtain ⟨x',y',n',size,good',both⟩ :=
    third r a x y n m D T' z _ o ten room' limit g
  obtain ⟨_,_,parts,remote,pos,fits,win,inside,active⟩ := good'
  obtain ⟨I,inst,p,f,w,id,id',f1,f2,rank,eq⟩ := change
  have inB : square r x' y' n' ⊆ square r x y n :=
    fun _ m ↦ Set.notMem_compl_iff.mp (Set.disjoint_left.mp inside m)
  exact ⟨T',z,o,x',y',n',faith',ev',parts.1,tags,remote,
    ⟨I,inst,p,f,w,id,id',f1,f2,rank.trans (Nat.le_add_left _ _),eq⟩,price,pos,
    long.trans ((Nat.mul_le_mul_left c size).trans_eq (Nat.mul_assoc c Z n').symm),
    fits,win,clear.mono_left inB,active,both⟩

end Patch

theorem boundedPatch : BoundedPatch :=
  fun d p b hd hp ↦ ⟨Patch.trialBound d p b,fun _ _ ↦ Patch.regularSquare hd hp⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
