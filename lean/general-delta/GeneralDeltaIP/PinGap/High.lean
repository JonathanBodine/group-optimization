import GeneralDeltaIP.PinGap.Replace

/-! # Charging a large amount to gain a constant fraction outside the pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b K r : ℕ}
    {W : ℤ} {P D U : Finset V}

omit [DecidableEq V] [Fintype V] in
theorem respond (nogap : ¬ M.gap W K) (few : P.card ≤ K)
    {p : V → ℤ} (off : ∀ i, i ∉ P → p i = 0) (bound : ∀ i, |p i| ≤ 2 * W)
    (hc : M.C U) : ∃ D, M.F D ∧ M.net p U ≤ 3 * M.net p D := by
  by_contra! miss
  exact nogap ⟨P,p,U,few,off,bound,hc,miss⟩

omit [Fintype V] in
theorem charge (D P : Finset V) (c : V → ℤ) :
    (∑ i ∈ D, if i ∈ P then c i else 0) = ∑ i ∈ D ∩ P, c i := by
  rw [← sum_filter]
  congr 1

theorem reduce (h : M.Rules b W) (none : ¬ M.pins K) (nogap : ¬ M.gap W K)
    (few : P.card ≤ K) :
    ∃ Q : Finset V, Q.card ≤ P.card + b ∧ 3*M.left Q ≤ 2*M.left P := by
  obtain ⟨U,hU,sep,eq⟩ := h.left_witness P
  have pos := pinned_pos h none few
  have cap := h.left_le P
  have wp : 0 < W := pos.trans_le cap
  let p := fun i ↦ if i ∈ P then 2*W else 0
  have bound (i) : |p i| ≤ 2*W := by unfold p; split <;> rw [abs_le] <;> constructor <;> omega
  obtain ⟨D,f,le⟩ := respond nogap few (p := p) (fun i hi ↦ ite_eq_right hi) bound hU
  have simpnet (S) : M.net p S = M.gain S - ((S ∩ P).card : ℤ)*(2*W) := by
    unfold net p
    rw [charge S P (fun _ ↦ 2*W),sum_const,nsmul_eq_mul]
  rw [simpnet,simpnet,eq,disjoint_iff_inter_eq_empty.mp sep] at le
  simp only [card_empty,Nat.cast_zero,zero_mul,sub_zero] at le
  have dis : Disjoint D P := by
    by_contra bad
    have hi : (1:ℤ) ≤ (D ∩ P).card := by
      exact_mod_cast card_pos.mpr (not_disjoint_iff_nonempty_inter.mp bad)
    have lo := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*W by omega)
    linarith [h.bound (h.real f)]
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,Nat.cast_zero,zero_mul,sub_zero] at le
  obtain ⟨Q,small,low⟩ := replace h P f
  rw [sdiff_eq_self_of_disjoint dis.symm] at small low
  exact ⟨Q,small,by omega⟩

end GroupOptimization.GeneralDeltaIP.Stable.Market
