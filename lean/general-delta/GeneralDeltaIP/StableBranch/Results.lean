import GeneralDeltaIP.StableBranch.Facts
import GeneralDeltaIP.StableBranch.Masks

/-! # Checking a pattern and computing the remaining vertices -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A B P : ∀ i, Finset (Fin (n i))}

private theorem clearCode {v : ∀ i, Fin (n i)}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (mask : SP E (fun i ↦ .mask (P i))) (index : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (∀ u ∈ P i, ¬ (G i).adj u (v i)))) := by
  refine mask.len.all (R := fun i u ↦ u ∈ P i → ¬ (G i).adj u (v i)) fun _ l u ↦ ?_
  have row := (graph.pull l).get (i := fun i ↦ i.2) u
  exact ((mask.pull l).mem u).imp (row.get (i := fun i ↦ v i.1) (index.pull l)).neg

theorem independentCode (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i))) :
    SP E (fun i ↦ .bit (decide (Independent (G i) (P i)))) := by
  simp_rw [bits_mask] at bits
  have check := bits.len.all (R := fun i v ↦ v ∈ P i → ∀ u ∈ P i, ¬ (G i).adj u v) ?_
  · exact check.iff fun _ ↦ ⟨fun h x hx y hy ↦ h y hy x hx, fun h _ hy _ hx ↦ h hx hy⟩
  · intro _ l v
    exact ((bits.pull l).mem v).imp (clearCode (graph.pull l) (bits.pull l) v)

theorem remainderCode (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (active : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (touched : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i)))
    (pattern : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (remainder (G i) (A i) (B i) (P i))) := by
  simp_rw [bits_mask] at active touched pattern ⊢
  refine active.len.mask fun _ l v ↦ ?_
  have clear := clearCode (graph.pull l) (pattern.pull l) v
  exact (((active.pull l).mem v).conj (((touched.pull l).mem v).neg.conj clear)).iff
    fun _ ↦ by simp only [remainder, mem_filter]

end GroupOptimization.GeneralDeltaIP.Stable
