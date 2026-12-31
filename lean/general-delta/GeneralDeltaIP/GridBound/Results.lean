import GeneralDeltaChallenges.GridExchange
import GeneralDeltaIP.TangleClosure.Cut

/-! # From a terminal-free bound to a bound on the smaller shore -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Finset
open scoped Classical

theorem fewestControlled_of_terminalFree (h : TerminalFree) : FewestControlled := by
  intro I _ V
  choose b bound using h V
  let H (q : ℕ) := (range (2*q+1)).sup b
  have mono : Monotone H := by
    intro p q le
    apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (f := b) (mem_range.mpr ((mem_range.mp hi).trans_le (by omega)))
  let g (q : ℕ) := 1 + q + H q
  refine ⟨g, fun _ _ le ↦ Nat.add_le_add (Nat.add_le_add_left le _) (mono le),
    fun q ↦ by unfold g; omega, ?_⟩
  intro E _ U T few X
  have shore (S : Set E) (small : Nat.card ↥(T ∩ S) ≤ cutOrder U S) :
      Nat.card S ≤ g (cutOrder U S) := by
    rw [Set.inter_comm] at small
    have cost := cutOrder_le_card U (S ∩ T)
    rw [← Nat.card_eq_fintype_card] at cost
    have order := cutOrder_diff_le U S (S ∩ T)
    rw [show S \ (S ∩ T) = S \ T by ext; simp] at order
    have low : cutOrder U (S \ T) ∈ range (2 * cutOrder U S + 1) :=
      mem_range.mpr (by omega)
    have size : Nat.card ↥(S \ T) ≤ H (cutOrder U S) :=
      (bound _ U T (S \ T) few (Set.disjoint_left.mpr fun _ hi ↦ hi.2) rfl).trans
        (Finset.le_sup (f := b) low)
    have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard S T
    rw [Nat.card_coe_set_eq] at size small ⊢
    unfold g
    omega
  rcases min_le_iff.mp (few.linked X) with left | right
  · exact (min_le_left ..).trans (shore X left)
  have other := shore Xᶜ (by rw [cutOrder_compl]; exact right)
  rw [cutOrder_compl] at other
  exact (min_le_right ..).trans other

end GroupOptimization.GeneralDeltaIP.Grid
