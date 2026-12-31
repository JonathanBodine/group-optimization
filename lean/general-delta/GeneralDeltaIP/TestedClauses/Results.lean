import GeneralDeltaIP.TestedClauses.Correct
import GeneralDeltaIP.ClausePricing.Code

/-! # Compiling the constraint system and evaluating its lifted predicate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause.Tested

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {g r : ℕ}
    {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Finset (Fin (n i)) → Prop}

theorem toGraph (data : Binary src (fun i ↦ input (C i) (w i))) :
    Binary src (fun i ↦ Stable.input (numbered (C i)) (domain (C i))
      (prices (w i))) := by
  refine Binary.map data.fst data fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.snd.snd.len
  have adj := graphCode (C := C) size d.snd.fst.snd
  have act := activeCode (C := C) size d.snd.fst.fst
  have pr := pricesCode (w := w) d.snd.snd
  simp only [Stable.input, domain, numbered, indexGraph_eq, indexBits]
  exact d.fst.both (adj.both (act.both pr))

theorem fromGraph {a : ∀ i, Reply (Fin (points (n i)).n)}
    (data : Binary src (fun i ↦ input (C i) (w i)))
    (out : Binary src (fun i ↦ (a i).encode (Numbering.fin (points (n i)).n))) :
    Binary src (fun i ↦ (recover (a i)).encode (Numbering.fin (n i))) := by
  refine Binary.map data.fst (data.snd.snd.pair out) fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.fst.len
  have bits : SP E (fun i ↦ (points (n i)).bits (pushSet (points (n i)) (a i).chosen)) :=
    d.snd.snd.congr fun _ ↦ (pushBits ..).symm
  exact ((d.snd.fst.conj (completeCode size bits)).iff
    (B := fun i ↦ (recover (a i)).ok) fun _ ↦ Iff.rfl).both (readCode size bits)

theorem test {X : ∀ i, Finset (Fin (points (n i)).n)}
    (data : Binary src (fun i ↦ input (C i) (w i)))
    (x : Binary src (fun i ↦ (Numbering.fin (points (n i)).n).bits (X i))) :
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (decode (X i))) := by
  refine Binary.map data.fst (data.snd.snd.pair x) fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.fst.len
  have b : SP E (fun i ↦ (points (n i)).bits (pushSet (points (n i)) (X i))) :=
    d.snd.congr fun _ ↦ (pushBits ..).symm
  exact readCode size b

theorem pricing : Pricing := by
  intro g d r Ω src n C w L arg ht size pack
  have data := bitData_iff.mp arg
  have tests : Polynomial.Tests src (fun i X ↦ L i (decode X)) := by
    have key := Binary.arg (fun i : Σ i, Finset (Fin (points (n i)).n) ↦ src i.1)
      fun i ↦ (Numbering.fin (points (n i.1)).n).bits i.2
    have exam := test (n := fun i ↦ n i.1) (key.fst.seq (data.pull Sigma.fst)) key.snd
    exact bitData_iff.mpr (ht.apply Sigma.fst key.fst exam)
  obtain ⟨a,opt,out⟩ := Polynomial.pricing g d r (bitData_iff.mpr (toGraph data))
    tests (fun i ↦ degree (size i)) (fun i ↦ indexPack _ (preserve _ r (pack i)))
  exact ⟨fun i ↦ recover (a i),fun i ↦ correct _ _ _ (opt i),
    bitData_iff.mpr (fromGraph (a := a) data (bitData_iff.mp out))⟩

end GroupOptimization.GeneralDeltaIP.Stable.Clause.Tested
