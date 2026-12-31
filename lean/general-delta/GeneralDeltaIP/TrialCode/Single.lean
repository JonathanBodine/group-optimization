import GeneralDeltaChallenges.TrialList
import GeneralDeltaIP.PatternCode.Results
import GeneralDeltaIP.WalkCode.Traffic
import GeneralDeltaIP.PeelCode.Results
import GeneralDeltaIP.PeelAssembly.Results
import GeneralDeltaIP.SmallSets.Results
import GeneralDeltaIP.WalkDual.Results

/-! # A single candidate from the routed dual certificate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Scan

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {Z : ∀ i, Solution (Fin (n i))}

theorem trialCode (K : ℕ) {z : ∀ i, Fin (n i)}
    {j : ∀ i, Fin (iterations (vertices (n i))).n}
    {q : ∀ i, Fin (guesses (vertices (n i)) K).n} {b : Ω → Bool}
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) (hj : SP E (fun i ↦ .idx (j i).val))
    (hq : SP E (fun i ↦ .idx (q i).val)) (hb : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ (trial (vertices (n i)) (G i) (A i) (Z i) K (z i) (j i) (q i) (b i)).encode
      (vertices (n i))) := by
  have start := routeData (Z := Z) graph set data hz
  have flow := fun i ↦ (routed _ _ _ _ (cert i)).1 (z i)
  have state := Peel.stateCode Peel.allResiduals flow hz start hj
  have path := Peel.pathCode hz state.snd
  have holes := smallEdges K (L := fun i ↦ states (n i)) (a := q)
    (statesCount (n := n) graph.len) hq
  have masks := (touchedCode path).both (patternCode path hz holes hb)
  refine Run.both (P := fun _ _ ↦ True) ?_ masks
  refine ((Run.zeroQ E).ltQ state.fst).congr fun i ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  simp [trial, current, vertices]

end GroupOptimization.GeneralDeltaIP.Stable.Scan
