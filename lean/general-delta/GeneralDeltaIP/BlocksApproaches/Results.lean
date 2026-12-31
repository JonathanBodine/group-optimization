import GeneralDeltaChallenges.BlocksTable
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Disjoint approach columns ending at the first row of tiles -/

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Rooms WallGraph

theorem approaches : Approaches := by
  intro E V G o L P r w ground n b Q posB table _ k
  let x (i : Fin (n+1)) := pos b w i.val
  have tile (i : Fin (n+1)) :=
    table.tile i.val 0 (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _)
  have pos0 : pos b w 0 = b := by simp [pos]
  have bound (i) : x i ≤ r := by
    have h := (tile i).fits.2.2.2.2.1
    unfold last at h
    unfold x
    omega
  have br : b ≤ r := by
    have h := (tile 0).fits.2.2.2.2.2
    unfold last at h
    omega
  have step (i) : touch G.a G.b (Torso.ordinary G o) (P (x i) (b-1)) (P (x i) b) := by
    have h := ground.layout.along (x i) (b-1) (bound i) (by omega)
    rwa [Nat.sub_add_cancel posB] at h
  choose s hs t ht edge using step
  let C (i) := rect P (x i) 0 (x i) (b-1)
  let D (i) := insert (t i) (C i)
  have col (i) (z) (hz : z ∈ D i) : ∃ j, j ≤ b ∧ z ∈ P (x i) j := by
    rcases hz with rfl | ⟨l,j,xl,lx,_,jb,h⟩
    · exact ⟨b,le_rfl,ht i⟩
    exact ⟨j,by omega,le_antisymm lx xl ▸ h⟩
  have endAt (i) : t i ∈ Q i.val 0 := by
    apply (tile i).contain
    refine ⟨x i,b,le_rfl,?_,pos0.le,?_,ht i⟩
    · unfold last x
      omega
    unfold last
    omega
  refine ⟨t,D,⟨?_,?_,?_,?_,?_⟩,endAt⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨l,hl,pl⟩ := col i z hi
    obtain ⟨m,hm,pm⟩ := col j z hj
    have eq := (ground.layout.apart _ _ _ _ (bound i) (hl.trans br) (bound j)
      (hm.trans br) z pl pm).1
    exact ne (Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0 < w+5 by omega)
      (Nat.add_left_cancel eq)))
  · intro i
    have tied := (rectangular ground.layout (x i) 0 (x i) (b-1)
      le_rfl (bound i) (Nat.zero_le _) (by omega)).2
    exact tied.adjoin ⟨x i,b-1,le_rfl,le_rfl,Nat.zero_le _,le_rfl,hs i⟩ (edge i)
  · intro i
    obtain ⟨z,hz⟩ := ground.layout.live _ _ (bound i) (Nat.zero_le _)
    exact ⟨z,Or.inr ⟨x i,0,le_rfl,le_rfl,le_rfl,Nat.zero_le _,hz⟩,
      Or.inr ⟨x i,0,Nat.zero_le _,bound i,le_rfl,Nat.zero_le _,hz⟩⟩
  · intro i
    exact ⟨Set.mem_insert _ _,i.val,0,Nat.zero_le _,Nat.le_of_lt_succ i.isLt,
      le_rfl,Nat.zero_le _,endAt i⟩
  rintro i z ⟨hit,l,j,_,ln,_,jn,hq⟩
  rcases hit with eq | ⟨u,v,_,ux,_,vb,hp⟩
  · exact eq
  have tile' := table.tile l j ln jn
  have ur := ux.trans (bound i)
  have vr : v ≤ r := by omega
  obtain ⟨a,c,_,au,jc,cv,g⟩ := tile'.onGrid
    ⟨hq,u,v,Nat.zero_le _,ur,Nat.zero_le _,vr,hp⟩
  have eq := (ground.layout.apart u v a c ur vr
    (au.trans tile'.fits.2.2.2.2.1.le) (cv.trans tile'.fits.2.2.2.2.2.le) z hp g).2
  unfold pos at jc
  omega

end GroupOptimization.GeneralDeltaIP.Blocks
