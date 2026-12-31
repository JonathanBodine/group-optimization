import GeneralDeltaChallenges.SegmentsSelect
import GeneralDeltaIP.TrackAgreement.Results

/-! # Two repeated rounds suffice for a simultaneous track assignment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem layoutsOf (same : Common) (away : Separated) (pick : Select) : Layouts := by
  intro h
  obtain ⟨k,assign⟩ := prepare h
  refine ⟨k*2,?_⟩
  intro n P inc good
  let r := k^(n+1)+1
  have validR : valid (rounds P r) := good _ _ _ _
  obtain ⟨K,_,d,L,bd,_,agree⟩ := assign (S := Fin h) (T := Fin h)
    (Fintype.card_fin _).le (Fintype.card_fin _).le _ validR
  obtain ⟨u,v,lt,eq⟩ := same (n := n) bd L.place
  obtain ⟨e⟩ : Nonempty (K × Fin 2 ↪ Fin (k*2)) := by
    apply Embedding.nonempty_of_card_le
    simpa only [Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul_right 2 bd
  exact pick L u v e lt eq agree (away L u v inc lt eq)

end GroupOptimization.GeneralDeltaIP.Segments
