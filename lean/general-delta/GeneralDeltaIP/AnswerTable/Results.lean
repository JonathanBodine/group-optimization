import GeneralDeltaIP.AnswerTable.Finish
import GeneralDeltaIP.ChooseReply.Results
import TrimodularIP.SearchCode.Compose

/-! # Selecting replies while combining their coverage guarantees -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem succeeds_of_above {n : ℕ} {w : Fin n → ℤ} {x y : Reply (Fin n)}
    {Y : Finset (Fin n)} (above : Above w x y) (h : succeeds w y Y) : succeeds w x Y := by
  obtain ⟨ok, le⟩ := above h.1
  exact ⟨ok, h.2.trans le⟩

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)} {w : ∀ i, Fin (n i) → ℤ}

/-- A successful winner must occur in the table. For each target it
suffices that one table entry promises a competitive reply. -/
theorem answerTable (P : ∀ i, Fin (m i) → Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (count : Binary src (fun i ↦ .idx (m i)))
    (body : ∃ b : ∀ i : Steps m, Reply (Fin (n i.1)),
      (∀ i, Answer (G i.1) (A i.1) (L i.1) (w i.1) (P i.1 i.2) (b i)) ∧
      Binary (fun i : Steps m ↦ Value.pair (src i.1) (.idx i.2.val))
        (fun i ↦ (b i).encode (Numbering.fin (n i.1)))) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (fun Y ↦ ∃ j, P i j Y) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨b, entry, code⟩ := body
  let v := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (v i)) :=
    Binary.tab count code
  obtain ⟨a, spec, out⟩ := firstCode arg.fst.fst arg.fst.snd.snd.snd data
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    obtain ⟨j, eq⟩ := (spec i).1 live
    rw [← eq] at live ⊢
    exact (entry ⟨i,j⟩).1 live
  · rintro Y ok ⟨j, hit⟩
    exact succeeds_of_above ((spec i).2 j) ((entry ⟨i,j⟩).2 Y ok hit)

theorem answerPair (P Q : ∀ i, Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (left : ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (P i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))))
    (right : ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (Q i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (fun Y ↦ P i Y ∨ Q i Y) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨x, hx, cx⟩ := left
  obtain ⟨y, hy, cy⟩ := right
  obtain ⟨a, spec, out⟩ := pairCode arg.fst.fst arg.fst.snd.snd.snd cx cy
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    rcases (spec i).1 live with eq | eq
    · rw [eq] at live ⊢
      exact (hx i).1 live
    · rw [eq] at live ⊢
      exact (hy i).1 live
  · rintro Y ok (hit | hit)
    · exact succeeds_of_above (spec i).2.1 ((hx i).2 Y ok hit)
    · exact succeeds_of_above (spec i).2.2 ((hy i).2 Y ok hit)

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
