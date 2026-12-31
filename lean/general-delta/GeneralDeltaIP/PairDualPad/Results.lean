import GeneralDeltaChallenges.PairDualBound
import GeneralDeltaIP.TimedPadding.Results

/-! # Padding an admissible path to standard border types -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem padData : PadData := by
  intro n h S T _ _ P hs ht incidence good
  obtain ⟨u⟩ : Nonempty (S ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hs)
  obtain ⟨v⟩ : Nonempty (T ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using ht)
  let Q : Road n (Fin h) (Fin h) :=
    ⟨P.base, P.jump, fun i ↦ Function.extend u (P.out i) 0, fun j ↦ Function.extend v (P.feed j) 0⟩
  refine ⟨Q,incidence,?_⟩
  intro I J _ _ p q x y
  exact preserve (table P p q x y) (table Q p q x y) u v (good p q x y) rfl
    (fun i ↦ u.injective.extend_apply (P.out (p i)) 0)
    (fun j ↦ v.injective.extend_apply (P.feed (q j)) 0)

end GroupOptimization.GeneralDeltaIP.PairDual
