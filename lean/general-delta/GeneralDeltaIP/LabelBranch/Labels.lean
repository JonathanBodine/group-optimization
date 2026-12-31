import GeneralDeltaIP.LabelBranch.Lift
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import TrimodularIP.SearchCode.Binary

/-! # Computing the residual label and testing a candidate -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {L : ∀ i, Labelling.{0} (n i)} {S : ∀ i, Finset (Fin (n i))}

private theorem sumCode (labels : SP E (fun i ↦ (L i).input))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    SP E (fun i ↦ .element (L i).e (∑ j ∈ S i, (L i).γ j)) := by
  simp_rw [bits_mask] at bits
  exact labels.labellingGroup.labelSum labels.snd.fst bits

theorem lessCode (labels : SP E (fun i ↦ (L i).input))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    SP E (fun i ↦ (less (L i) (S i)).input) := by
  have new := labels.labellingGroup.groupSub (a := fun i ↦ (L i).r)
    (b := fun i ↦ ∑ j ∈ S i, (L i).γ j) labels.snd.snd (sumCode labels bits)
  exact labels.fst.both (labels.snd.fst.both new)

theorem acceptsCode {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (active : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (labels : SP E (fun i ↦ (L i).input))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    SP E (fun i ↦ .bit (decide (accepts (G i) (A i) (L i) (S i)))) := by
  have check := (sumCode labels bits).eqFin
    (i := fun i ↦ (L i).e.symm (∑ j ∈ S i, (L i).γ j))
    (j := fun i ↦ (L i).e.symm (L i).r) labels.snd.snd
  exact ((subsetCode bits active).conj ((independentCode graph bits).conj check)).iff
    fun _ ↦ by simp [accepts]

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
