import GeneralDeltaIP.ConsolePark.Results
import GeneralDeltaIP.ConsoleConflict.Results
import GeneralDeltaIP.ConsoleKit.Results
import GeneralDeltaIP.AnchorsEnd.Results

/-! # A bounded working interval cannot exchange two signals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem noSwap : NoSwap := by
  intro S T _ _
  let b := Anchors.budget S T
  refine ⟨3*b+2,?_⟩
  intro n E C _ P q valid path l r i j u v space ij uv swap
  obtain ⟨U,hm,ha⟩ := makeKit P _ (roadLinks P q path)
  obtain ⟨D,few,ok⟩ := Anchors.endTests (road P q)
  have free : 3*b+2 < n+1 := Nat.lt_of_le_of_lt (Nat.le_add_left _ r.val) space.2
  have perm := park U l r i j u v space ij uv (hm.symm ▸ swap)
  have test := panels U free perm D few
  apply conflict P q valid D ok
  unfold realizesPanel at test
  rwa [ha] at test

end GroupOptimization.GeneralDeltaIP.Console
