import GeneralDeltaChallenges.BrickWall
import GeneralDeltaIP.BrickUnique.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Shared sides and a distinct top edge for each wall brick -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Tracks Wall

theorem meet : Meet := by
  intro r v e pos draw
  have shared (j k : Tile r) (a b : Fin 6)
      (hx : x j + dx (start a) = x k + dx (start b))
      (hy : y j + dy (start a) = y k + dy (start b))
      (hx' : x j + dx (finish a) = x k + dx (finish b))
      (hy' : y j + dy (finish a) = y k + dy (finish b)) :
      (Set.range (e j) ∩ Set.range (e k)).Nonempty := by
    refine ⟨e j a,⟨a,rfl⟩,b,Eq.symm (unique r _ _ ?_ ?_)⟩
    · rw [(draw j a).1,(draw k b).1]
      apply (wallPoints r).2.2
      · rwa [(pos j _).1,(pos k _).1]
      rwa [(pos j _).2,(pos k _).2]
    rw [(draw j a).2,(draw k b).2]
    apply (wallPoints r).2.2
    · rwa [(pos j _).1,(pos k _).1]
    rwa [(pos j _).2,(pos k _).2]
  refine ⟨fun j ↦ ⟨_,0,rfl⟩,?_,?_⟩
  · intro i j l adj
    apply shared (i,j) (i,l) 2 5 <;>
      norm_num [x,y,dx,dy,start,finish,Fin.val_add] <;> omega
  intro i k j adj
  by_cases parity : i.val % 2 = 0
  · apply shared (i,j) (k,j) 4 1 <;>
      norm_num [x,y,dx,dy,start,finish,Fin.val_add] <;> omega
  apply shared (i,j) (k,j) 3 0 <;>
    norm_num [x,y,dx,dy,start,finish,Fin.val_add] <;> omega

theorem many : Many := by
  intro r v e pos draw
  have inj : Function.Injective (fun j ↦ e j 0) := by
    intro i j eq
    have same := congrArg (lo r) eq
    change lo r (e i 0) = lo r (e j 0) at same
    rw [(draw i 0).1,(draw j 0).1] at same
    have rows := congrArg row same
    have cols := congrArg col same
    rw [(pos i _).2,(pos j _).2] at rows
    rw [(pos i _).1,(pos j _).1] at cols
    unfold x at cols
    unfold y at rows
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa only [Tile,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective _ inj

end GroupOptimization.GeneralDeltaIP.Brick
