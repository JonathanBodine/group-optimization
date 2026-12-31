import GeneralDeltaIP.StableRecover.Call
import GeneralDeltaIP.StableValue.Results
import TrimodularIP.SearchCode.Compose

/-! # Calling the smaller packing program only on enabled cuts -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {r : ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {c : ∀ i, Cut (Fin (n i))}

private theorem enabledValue (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (item : Binary src (fun i ↦ (c i).encode (Numbering.fin (n i))))
    (pack : ∀ i, Pack (G i) (rest (G i) (A i) (c i)) r)
    (good : ∀ i, enabled (G i) (c i)) :
    Binary src (fun i ↦ .rat (credit (G i) (A i) (w i) (c i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have small : Binary src (fun i ↦ input (G i) (rest (G i) (A i) (c i)) (w i)) := by
    refine Binary.map seed (arg.pair item) fun F h ↦ ?_
    have graph := h.fst.snd.fst
    have left := remainderCode graph h.fst.snd.snd.fst h.snd.snd.fst h.snd.snd.snd
    exact h.fst.fst.both (graph.both (left.both h.fst.snd.snd.snd))
  have val := callValue code small pack
  have gain : Binary src (fun i ↦ .rat (∑ j ∈ (c i).chosen, w i j : ℤ)) := by
    refine Binary.map seed (arg.pair item) fun _ h ↦ ?_
    exact profitCode h.fst.snd.snd.snd h.snd.snd.snd
  refine Binary.map seed (gain.pair val) fun _ h ↦ (h.fst.addQ h.snd).congr fun i ↦ ?_
  rw [credit, ite_eq_left (good i), Int.cast_add]

theorem creditCode (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (item : Binary src (fun i ↦ (c i).encode (Numbering.fin (n i))))
    (pack : ∀ i, Pack (G i) (A i) (r+1))
    (sound : ∀ i, (c i).ready → (c i).block ⊆ A i ∧ Odd (G i) (c i).block ∧
      (c i).chosen ⊆ (c i).block) :
    Binary src (fun i ↦ .rat (credit (G i) (A i) (w i) (c i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  let C := fun i ↦ enabled (G i) (c i)
  have test : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed (arg.pair item) fun _ h ↦ ?_
    have ind := independentCode h.fst.snd.fst h.snd.snd.snd
    exact (h.snd.fst.conj ind).iff fun _ ↦ Iff.rfl
  refine Binary.split (C := C) test ?_ ?_
  · let π := Subtype.val (p := C)
    refine enabledValue code (arg.pull π) (item.pull π) ?_ (fun i ↦ i.property)
    intro i
    obtain ⟨sub, odd, part⟩ := sound (π i) i.property.1
    exact (branchFacts sub part i.property.2).pack (pack (π i)) odd
  · let π := Subtype.val (p := fun i ↦ ¬ C i)
    refine Binary.map (seed.pull π) (seed.pull π) fun F _ ↦ (Run.zeroQ F).congr fun i ↦ ?_
    rw [credit, ite_eq_right i.property, Int.cast_zero]

end GroupOptimization.GeneralDeltaIP.Stable
