import GeneralDeltaChallenges.ExchangeLine

/-! # Badly separated contacts yield a local exchange -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem middle : Middle := by
  intro n h i k sep hi _ l prev
  by_cases hl : h l
  · left
    exact ⟨l,i,le_rfl,by omega,by omega,hl,hi,by intros; omega⟩
  let j : Fin n := ⟨i.val+1,by omega⟩
  have step : j.val = i.val+1 := rfl
  by_cases hj : h j
  · left
    exact ⟨i,j,by omega,by omega,by omega,hi,hj,by intros; omega⟩
  right
  refine ⟨j,by omega,by omega,?_⟩
  intro t lo high ne
  rcases show t = l ∨ t = j by omega with rfl|rfl
  · exact hl
  · exact hj

theorem finiteOf (no : NoSwap) (three : Triple) (two : Pair) : FiniteContact := by
  intro S T _ _
  obtain ⟨b,stop⟩ := no S T
  refine ⟨b+1,?_⟩
  rintro n C P q valid path c i k ⟨left,right⟩ hi hk
  by_contra! sep
  let l : Fin (n+1) := ⟨i.val-1,by omega⟩
  have prev : l.val+1 = i.val := by dsimp [l]; omega
  rcases middle (hit P c) i k sep hi hk l prev with
    ⟨a,j,lo,aj,jk,ha,hj,clear⟩|⟨j,ij,jk,clear⟩
  · exact stop P q valid path a k a j a j ⟨by omega,by omega⟩
      ⟨le_rfl,aj,jk.le⟩ ⟨le_rfl,aj,jk.le⟩ (three P q path c a j k aj jk ha hj hk clear)
  · exact stop P q valid path l k i j l i ⟨by omega,by omega⟩
      ⟨by omega,ij,jk.le⟩ ⟨le_rfl,by omega,by omega⟩
      (two P q path c l i j k (by omega) ij jk hi hk clear)

end GroupOptimization.GeneralDeltaIP.Exchange
