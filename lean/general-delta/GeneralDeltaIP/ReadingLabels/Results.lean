import GeneralDeltaChallenges.ReadingPrice
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram
import TrimodularIP.SearchCode.Compose

/-! # Changing labels and costs to potential coordinates

Evaluate the original labels on every column and subtract the offset
label from the target. The supplied column count also covers matrices
with no rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {N m : Ω → ℕ}
  {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
  {L : ∀ i, Labelling.{0} (N i)} {z c : ∀ i, Fin (N i) → ℤ}

theorem shiftedCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (m i)))
    (matrix : Binary src (fun i ↦ .integerMatrix (A i)))
    (lab : Binary src (fun i ↦ (L i).input))
    (offset : Binary src (fun i ↦ .integerVector (z i))) :
    Binary src (fun i ↦ (shifted (A i) (L i) (z i)).input) := by
  have labels : Binary src (fun i ↦ .labels (L i).e (shifted (A i) (L i) (z i)).γ) := by
    refine Binary.integer seed (size.pair (matrix.pair lab)) fun _ hs h ↦ ?_
    refine (h.fst.integer hs).vec fun D l j ↦ ?_
    have col : SP D (fun i ↦ .heights ((A i.1).col i.2)) := (h.snd.fst.pull l).matrixColumn j
    exact (h.snd.snd.pull l).evaluateZ col (l.silent hs)
  have sub : Binary src (fun i ↦ .element (L i).e (label (L i).γ (z i))) :=
    Binary.integer seed (lab.pair offset) fun _ hs h ↦ h.fst.evaluateZ (x := z) h.snd hs
  refine Binary.map seed (lab.pair (labels.pair sub)) fun _ h ↦ ?_
  exact h.fst.fst.both (h.snd.fst.both
    (h.fst.labellingGroup.groupSub (a := fun i ↦ (L i).r)
      (b := fun i ↦ label (L i).γ (z i)) h.fst.snd.snd h.snd.snd))

theorem priceCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (m i)))
    (matrix : Binary src (fun i ↦ .integerMatrix (A i)))
    (cost : Binary src (fun i ↦ .integerVector (c i))) :
    Binary src (fun i ↦ .integerVector (price (A i) (c i))) := by
  refine Binary.map seed (size.pair (matrix.pair cost)) fun E h ↦ ?_
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := h.snd.fst
  have tr : SP E (fun i ↦ .integerMatrix (A i)ᵀ) := mat.transposed h.fst
  exact negProgram (tr.matrixVecZ h.snd.snd)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
