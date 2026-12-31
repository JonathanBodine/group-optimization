import GeneralDeltaIP.CliqueUndo.Results
import GeneralDeltaIP.CliqueStart.Results

/-! # From cost improvement for a pinned complete list to the cover theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

theorem edge_count (n : ℕ) : n ≤ Nat.card (Edge (n+1)) := by
  let a (i : Fin n) : Edge (n+1) := ⟨(0,i.succ),Fin.succ_pos i⟩
  have inj : Injective a := fun _ _ eq ↦ Fin.succ_injective _
    (congrArg (fun e : Edge (n+1) ↦ e.val.2) eq)
  exact (Nat.card_fin n).symm.trans_le (Nat.card_le_card_of_injective a inj)

theorem restore : Restore := by
  intro step D hd
  obtain ⟨b,budget⟩ := repair D hd
  obtain ⟨l,N,hl,improve⟩ := step D b hd budget
  refine ⟨b,l,N,?_⟩
  intro n hn E _ L cap minor
  obtain ⟨q,P,spec⟩ := locate _ _ minor
  obtain ⟨C,M,i,j,t,A,W,f,le,cost,ker,cells,marked⟩ := undo D b l N hl
    (startWithBudget D b budget) improve (modTwo L) (n+1) q P (Nat.succ_pos _)
    (hn.trans (Nat.le_succ _)) ⟨L,cap,rfl⟩ spec
  refine ⟨C,M,i,j,t,A,W,f,Set.range q,le,cost,ker,cells,marked,?_⟩
  rw [Nat.card_coe_set_eq,Set.ncard_range_of_injective spec.1]
  exact edge_count n

end GroupOptimization.GeneralDeltaIP.Clique
