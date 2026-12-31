import GeneralDeltaIP.LabelBranch.Labels
import TrimodularIP.SearchCode.Problem

/-! # Labelled branch programs

A direct offer stores its acceptance bit together with the proposed set.
A recursive offer combines the answer on the remaining graph with the
chosen pattern, leaving the success bit unchanged.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {g r : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {L : ∀ i, Labelling.{0} (n i)} {w : ∀ i, Fin (n i) → ℤ}

theorem callLabelled (code : At g r)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, optimal (G i) (A i) (L i) (w i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨q,d,e,run⟩ := code
  have solve : Procedure (fun i ↦ request (G i) (A i) (L i) (w i)) (fun i out ↦
      ∃ b, optimal (G i) (A i) (L i) (w i) b ∧ out = b.encode (Numbering.fin (n i))) :=
    ⟨q,d,e,fun i ↦ run _ _ _ _ (size i) (pack i)⟩
  obtain ⟨out,h,spec⟩ := Procedure.iff_binary.mp solve
  choose b opt eq using spec
  exact ⟨b,opt,arg.seq (h.congr eq)⟩

theorem directCode {S : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (set : Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    ∃ a : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (a i) ∧
        (accepts (G i) (A i) (L i) (S i) → succeeds (w i) (a i) (S i))) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ ⟨accepts (G i) (A i) (L i) (S i), S i⟩,
    fun _ ↦ ⟨id,fun h ↦ ⟨h,le_rfl⟩⟩,?_⟩
  refine Binary.map arg.fst.fst (arg.pair set) fun _ h ↦ ?_
  exact (acceptsCode h.fst.fst.snd.fst h.fst.fst.snd.snd.fst h.fst.snd h.snd).both h.snd

theorem liftCode (code : At g r) {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (data : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) (r+1))
    (sound : ∀ i, (a i).block ⊆ A i ∧ Odd (G i) (a i).block ∧ (a i).chosen ⊆ (a i).block)
    (on : ∀ i, enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (b i) ∧
        ∀ Y, accepts (G i) (A i) (L i) Y → Y ∩ (a i).block = (a i).chosen →
          succeeds (w i) (b i) Y) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  have sub : Binary src (fun i ↦ request (G i) (rest (G i) (A i) (a i))
      (less (L i) (a i).chosen) (w i)) := by
    refine Binary.map arg.fst.fst (arg.pair data.snd) fun _ h ↦ ?_
    have graph := h.fst.fst.snd.fst
    have region := remainderCode graph h.fst.fst.snd.snd.fst h.snd.fst h.snd.snd
    have labels := lessCode h.fst.snd h.snd.snd
    exact (h.fst.fst.fst.both (graph.both (region.both h.fst.fst.snd.snd.snd))).both labels
  obtain ⟨b,opt,reply⟩ := callLabelled code sub size fun i ↦
    (branchFacts (sound i).1 (sound i).2.2 (on i).2).pack (pack i) (sound i).2.1
  refine ⟨fun i ↦ extend (a i).chosen (b i),
    fun i ↦ liftReply (sound i).1 (sound i).2.2 (on i) (opt i),?_⟩
  refine Binary.map arg.fst.fst (data.snd.snd.pair reply) fun _ h ↦ ?_
  exact h.snd.fst.both (unionCode h.fst h.snd.snd)

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
