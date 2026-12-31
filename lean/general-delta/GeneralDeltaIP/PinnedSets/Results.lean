import GeneralDeltaIP.PinnedSets.Basic
import GeneralDeltaIP.ValueRec.Results

/-! # Implementing pin constraints by a call to the ordinary optimizer -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
  {G : ∀ i, Graph (Fin (n i))} {A P T : ∀ i, Finset (Fin (n i))}
  {w : ∀ i, Fin (n i) → ℤ}

theorem callOrdinary (r : ℕ) (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ S : ∀ i, Finset (Fin (n i)), (∀ i, Optimum (G i) (A i) (w i) (S i)) ∧
      Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  obtain ⟨q,d,e,run⟩ := ordinary r
  have solve : Procedure (fun i ↦ input (G i) (A i) (w i)) (fun i out ↦
      ∃ S, Optimum (G i) (A i) (w i) S ∧ out = (Numbering.fin (n i)).bits S) :=
    ⟨q,d,e,fun i ↦ run _ _ _ (pack i)⟩
  obtain ⟨out,code,spec⟩ := Procedure.iff_binary.mp (solve.pre arg)
  choose S opt eq using spec
  exact ⟨S,opt,code.congr eq⟩

theorem pinnedCode (r : ℕ) (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (target : Binary src (fun i ↦ (Numbering.fin (n i)).bits (T i)))
    (pack : ∀ i, Pack (G i) (A i) r) (inside : ∀ i, P i ⊆ A i) (sub : ∀ i, T i ⊆ P i) :
    ∃ S : ∀ i, Finset (Fin (n i)),
      (∀ i, pinned (G i) (A i) (w i) (P i) (T i) (S i) ∧
        (Independent (G i) (T i) → S i ∩ P i = T i)) ∧
      Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  let B := fun i ↦ remainder (G i) (A i) (P i) (T i)
  have bits : Binary src (fun i ↦ (Numbering.fin (n i)).bits (B i)) := by
    refine Binary.map arg.fst (arg.snd.pair (pins.pair target)) fun _ h ↦ ?_
    exact remainderCode h.fst.fst h.fst.snd.fst h.snd.fst h.snd.snd
  have request : Binary src (fun i ↦ input (G i) (B i) (w i)) :=
    arg.fst.pair (arg.snd.fst.pair (bits.pair arg.snd.snd.snd))
  obtain ⟨S,opt,answer⟩ := callOrdinary r request fun i ↦
    Pack.mono (pack i) (remainder_inside _ _ _ _)
  have eq (i : Ω) : (fun a b : Fin (n i) ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (n i))) := Subsingleton.elim _ _
  refine ⟨fun i ↦ fillPins (G i) (T i) (S i),?_,?_⟩
  · intro i
    have valid := fillPins_spec (inside i) (sub i) (opt i)
    rw [eq i] at valid
    exact valid
  refine Binary.map arg.fst (arg.snd.fst.pair (target.pair answer)) fun _ h ↦ ?_
  have ok := independentCode h.fst h.snd.fst
  have filled := unionCode h.snd.fst h.snd.snd
  have empty : ∀ {E : Env Ω}, SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ (Numbering.fin (n i)).bits ∅) := by
    intro E size
    simp_rw [bits_mask]
    exact size.empty
  refine (ok.ite filled (empty h.snd.fst.len)).congr fun i ↦ ?_
  by_cases valid : Independent (G i) (T i) <;> simp [fillPins,valid]
  rw [eq i]

end GroupOptimization.GeneralDeltaIP.Stable
