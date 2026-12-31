import GeneralDeltaIP.MarginalDrops.Basic

/-! # Diminishing drops along a chain of pin sets -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b : ℕ} {W : ℤ}

theorem Rules.supermodular (h : M.Rules b W) (P Q : Finset V) :
    M.left P + M.left Q ≤ M.left (P ∩ Q) + M.left (P ∪ Q) := by
  obtain ⟨U, hu, du, eu⟩ := h.left_witness P
  obtain ⟨T, ht, dt, et⟩ := h.left_witness Q
  have cup : Disjoint (U ∪ T) (P ∩ Q) :=
    disjoint_union_left.mpr ⟨du.mono_right inter_subset_left, dt.mono_right inter_subset_right⟩
  have cap : Disjoint (U ∩ T) (P ∪ Q) :=
    disjoint_union_right.mpr ⟨du.mono_left inter_subset_left, dt.mono_left inter_subset_right⟩
  refine le_trans ?_ (add_le_add (le_left (h.cup hu ht) cup) (le_left (h.cap hu ht) cap))
  rw [← eu, ← et, gain, gain, gain, gain, sum_union_inter]

theorem Rules.drop_mono (h : M.Rules b W) {P Q : Finset V} (sub : Q ⊆ P)
    {i : V} (fresh : i ∉ P) :
    M.left P - M.left (insert i P) ≤ M.left Q - M.left (insert i Q) := by
  have cap : P ∩ insert i Q = Q := by
    ext x
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hx, he⟩ ↦ he.resolve_left (fun e ↦ fresh (e ▸ hx)),
      fun hx ↦ ⟨sub hx, .inr hx⟩⟩
  have cup : P ∪ insert i Q = insert i P := by
    rw [union_comm, insert_union, union_eq_right.mpr sub]
  have bound := h.supermodular P (insert i Q)
  rw [cap, cup] at bound
  omega

/-- The last pin pays its full marginal drop when removed. If retained,
its drop in the smaller instance is at least as large. -/
theorem Rules.chain (h : M.Rules b W) (P : Finset V) :
    ∃ d : V → ℤ, (∀ i ∈ P, d i ≤ W) ∧
      (∀ U : Finset V, M.left (P \ U) ≤ M.left P + ∑ i ∈ U ∩ P, d i) ∧
      M.left ∅ = M.left P + ∑ i ∈ P, d i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i P fresh ih =>
    obtain ⟨d, upper, bound, total⟩ := ih
    let e := fun x ↦ if x = i then M.left P - M.left (insert i P) else d x
    have same {S : Finset V} (sub : S ⊆ P) : ∑ x ∈ S, e x = ∑ x ∈ S, d x :=
      sum_congr rfl fun x hx ↦ ite_eq_right (show x ≠ i from fun eq ↦ fresh (eq ▸ sub hx))
    have amount : e i = M.left P - M.left (insert i P) := ite_eq_left rfl
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | old
      · rw [amount]
        exact (sub_le_self _ (M.left_nonneg _)).trans (h.left_le _)
      rw [show e x = d x from ite_eq_right (show x ≠ i from fun eq ↦ fresh (eq ▸ old))]
      exact upper x old
    · intro U
      have prev := bound U
      by_cases mem : i ∈ U
      · have eq : U ∩ insert i P = insert i (U ∩ P) := by
          ext x
          by_cases ex : x = i <;> simp [ex, mem]
        rw [insert_sdiff_of_mem _ mem, eq, sum_insert (by simp [fresh]), amount,
          same inter_subset_right]
        omega
      have eq : U ∩ insert i P = U ∩ P := by
        ext x
        by_cases ex : x = i <;> simp [ex, mem]
      rw [insert_sdiff_of_notMem _ mem, eq, same inter_subset_right]
      have drop := h.drop_mono (show P \ U ⊆ P from sdiff_subset) fresh
      omega
    · rw [sum_insert fresh, amount, same Subset.rfl]
      omega

end GroupOptimization.GeneralDeltaIP.Stable.Market
