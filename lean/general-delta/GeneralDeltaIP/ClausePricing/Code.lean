import GeneralDeltaIP.ClausePricing.Correct
import GeneralDeltaIP.LabelRec.Results
import GeneralDeltaIP.ClausePacking.Results
import GeneralDeltaIP.ClauseWeights.Results
import GeneralDeltaIP.ClauseGraph.Results

/-! # Calling the labelled optimizer on the graph of signed bits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {g r : ℕ}
    {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Labelling.{0} (n i)}

theorem toGraph (data : Binary src (fun i ↦ input (C i) (w i) (L i))) :
    Binary src (fun i ↦ Labelled.request (numbered (C i)) (domain (C i))
      (labels (L i)) (prices (w i))) := by
  refine Binary.map data.fst data fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.snd.snd.fst.len
  have adj := graphCode (C := C) size d.snd.fst.snd
  have act := activeCode (C := C) size d.snd.fst.fst
  have pr := pricesCode (w := w) d.snd.snd.fst
  have lab := labelsCode (L := L) d.snd.snd.snd
  simp only [Labelled.request, Stable.input, domain, numbered, indexGraph_eq, indexBits]
  exact (d.fst.both (adj.both (act.both pr))).both lab

theorem fromGraph {a : ∀ i, Reply (Fin (points (n i)).n)}
    (data : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (out : Binary src (fun i ↦ (a i).encode (Numbering.fin (points (n i)).n))) :
    Binary src (fun i ↦ (recover (a i)).encode (Numbering.fin (n i))) := by
  refine Binary.map data.fst (data.snd.snd.fst.pair out) fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.fst.len
  have bits : SP E (fun i ↦ (points (n i)).bits (pushSet (points (n i)) (a i).chosen)) :=
    d.snd.snd.congr fun _ ↦ (pushBits ..).symm
  exact ((d.snd.fst.conj (completeCode size bits)).iff
    (B := fun i ↦ (recover (a i)).ok) fun _ ↦ Iff.rfl).both (readCode size bits)

theorem optimize (data : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Packing (C i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)), (∀ i, answer (C i) (w i) (L i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨a,opt,out⟩ := Labelled.callLabelled (labelledPricing g r)
    (n := fun i ↦ (points (n i)).n) (G := fun i ↦ numbered (C i))
    (A := fun i ↦ domain (C i)) (L := fun i ↦ labels (L i)) (w := fun i ↦ prices (w i))
    (toGraph data) size (fun i ↦ indexPack _ (preserve _ r (pack i)))
  exact ⟨fun i ↦ recover (a i),fun i ↦ correct _ _ _ (opt i),fromGraph (a := a) data out⟩

end GroupOptimization.GeneralDeltaIP.Stable.Clause
