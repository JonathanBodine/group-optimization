import GeneralDeltaIP.PolynomialStable.Test
import GeneralDeltaIP.AnswerTable.Results

/-! # Selecting a reply from polynomially tested alternatives -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

open private succeeds_of_above from GeneralDeltaIP.AnswerTable.Results

theorem answerTable (P : ∀ i, Fin (m i) → Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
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
  obtain ⟨a, spec, out⟩ := firstCode arg.fst arg.snd.snd.snd data
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    obtain ⟨j, eq⟩ := (spec i).1 live
    rw [← eq] at live ⊢
    exact (entry ⟨i,j⟩).1 live
  · rintro Y ok ⟨j, hit⟩
    exact succeeds_of_above ((spec i).2 j) ((entry ⟨i,j⟩).2 Y ok hit)

theorem answerPair (P Q : ∀ i, Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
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
  obtain ⟨a, spec, out⟩ := pairCode arg.fst arg.snd.snd.snd cx cy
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

def OnCut (g d r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Cut (Fin (n i))},
    Binary src (fun i ↦ input (G i) (A i) (w i)) →
    Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) →
    Tests src L → (∀ i, Checkable g d (L i)) → (∀ i, Pack (G i) (A i) r) →
    (∀ i, sound (G i) (A i) (a i)) →
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))

theorem noneEnabled {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (no : ∀ i, ¬ enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ failure _,?_,failCode arg.fst (Binary.map arg.fst arg.snd.snd.fst fun _ h ↦ h.len)⟩
  refine fun i ↦ ⟨fun h ↦ h.elim,?_⟩
  rintro Y ok ⟨ready,eq⟩
  have sub : (a i).chosen ⊆ Y := eq ▸ inter_subset_left
  exact (no i ⟨ready, fun _ hu _ hv ↦ ok.2.1 (sub hu) (sub hv)⟩).elim

theorem emptyCut (g d : ℕ) : OnCut g d 0 := by
  intro Ω src n G A L w a arg _ _ _ pack valid
  refine noneEnabled arg fun i h ↦ ?_
  obtain ⟨sub,odd,_⟩ := valid i h.1
  exact Pack.no_odd (Pack.mono (pack i) sub) odd

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
