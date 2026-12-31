import GeneralDeltaChallenges.ReadingPrice
import GeneralDeltaIP.PairPricing.Check

/-! # Checking a proposed answer in the original equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {B : ∀ i, Chart (J i).n}
    {I : ∀ i, Box (J i).n} {z c : ∀ i, Fin (J i).n → ℤ} {g q D : ℕ}

theorem replyCode {a : ∀ i, Stable.Box.Result (B i).m}
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (info : Binary src (fun i ↦ (B i).input))
    (off : Binary src (fun i ↦ .integerVector (z i)))
    (ok : Binary src (fun i ↦ .bit (decide (constants (B i).A (I i) (z i)))))
    (item : Binary src (fun i ↦ (a i).encode)) :
    Binary src (fun i ↦ reply (J i) (B i) (I i) (z i) (a i)) := by
  have eq := Duo.checkCode arg off
  have lifted : Binary src (fun i ↦ .integerVector (lift (B i).A (z i) (a i).x)) :=
    Binary.map arg.fst (off.pair (info.fst.pair item.snd)) fun _ h ↦
      h.fst.addHeights (h.snd.fst.matrixVecZ h.snd.snd)
  refine Binary.map arg.fst ((item.fst.pair (ok.pair eq)).pair lifted) fun E h ↦ ?_
  have test := h.fst.fst.conj (h.fst.snd.fst.conj h.fst.snd.snd)
  exact test.ite ((Run.yes E).both h.snd) ((Run.no E).both (.no E))

end GroupOptimization.GeneralDeltaIP.Gain.Reading
