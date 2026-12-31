import GeneralDeltaChallenges.BlocksTable
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.TiersWidth.Results

/-! # Fitting a table of blocks inside the innermost separator -/

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Rooms

theorem setup_of : TableExists → TableLayout → Chain → Approaches → Setup := by
  intro build layout chain approach E V G o L P r w ground n k kn room
  let l := 3*(n+1)
  let b := base k l
  change last b w n + l + 1 ≤ r at room
  have bp : 0 < b := by unfold b base; omega
  have space : k + 2*l + 2 ≤ r := by
    unfold last pos b base at room
    omega
  have bounds (i : ℕ) (hi : i ≤ n) :
      k+l+1 ≤ pos b w i ∧ last b w i ≤ r-l-1 := by
    have := Nat.mul_le_mul_left (w+5) hi
    unfold last pos b base at room ⊢
    omega
  obtain ⟨Q,table⟩ := build ground n b bp (by omega)
  have grid := layout ground table
  refine ⟨Q,?_,ground.rim.trans (Set.insert_subset_insert Set.subset_union_left),
    ?_,kn,grid,fun i hi ↦ (table.tile i 0 hi (Nat.zero_le _)).spoke,
    approach ground bp table grid k⟩
  · apply chain ground (show 0 < l by unfold l; omega) space
    · rintro z ⟨i,j,_,hi,_,hj,hz⟩
      exact (table.tile i j hi hj).sub hz
    · exact (rectangular grid 0 0 n n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl).2
    · have tile := table.tile 0 0 (Nat.zero_le _) (Nat.zero_le _)
      obtain ⟨_,_,xu,yv,ur,vr⟩ := tile.fits
      obtain ⟨z,hz⟩ := ground.layout.live (pos b w 0) (pos b w 0) (by omega) (by omega)
      have mem : z ∈ Q 0 0 :=
        tile.contain ⟨_,_,le_rfl,by omega,le_rfl,by omega,hz⟩
      exact ⟨z,⟨0,0,le_rfl,Nat.zero_le _,le_rfl,Nat.zero_le _,mem⟩,
        _,_,Nat.zero_le _,by omega,Nat.zero_le _,by omega,hz⟩
    rintro z ⟨⟨i,j,_,hi,_,hj,hz⟩,old⟩
    obtain ⟨x,y,xl,xr,yl,yr,h⟩ := (table.tile i j hi hj).onGrid ⟨hz,old⟩
    exact ⟨x,y,(bounds i hi).1.trans xl,xr.trans (bounds i hi).2,
      (bounds j hj).1.trans yl,yr.trans (bounds j hj).2,h⟩
  apply Tiers.transfer (square ground.layout 0 0 k (by omega) (by omega)) _
    (fun _ _ _ _ _ edge ↦ edge)
  rintro z ⟨i,j,_,hi,_,hj,hz⟩
  exact Or.inr ⟨i,j,Nat.zero_le _,by omega,Nat.zero_le _,by omega,hz⟩

end GroupOptimization.GeneralDeltaIP.Blocks
