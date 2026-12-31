import GeneralDeltaIP.OrderPorts.Compare

/-!
# Charging upward cuts to the port packing limit

Use the indicator of a proper upper set as a potential. Each trace
coordinate is a difference of indicators on its occurrence. Thus a
family whose total indicator oscillates by at most one per occurrence
needs no correction in the packing limit.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}


open scoped Classical

noncomputable def bit {V : Type} (U : Set V) (x : V) : ℤ := if x ∈ U then 1 else 0

theorem bit_diff {V : Type} (U : Set V) (x y : V) : |bit U y - bit U x| ≤ 1 := by
  unfold bit
  split <;> split <;> decide

variable (h : D.Valid (.cographic v G) K P) (base : Fin v)
include h base

private theorem feasible_bit {U : Set (Fin v)} (proper : @UpCut _ (order D G) U) :
    D.Feasible (.cographic v G) (tension G (bit U)) := by
  have mono : Preserves D G (bit U) := by
    intro x y xy
    by_cases hx : x ∈ U
    · simp [bit, hx, proper.1 xy hx]
    simp only [bit, ite_eq_right hx]
    exact ite_nonneg zero_le_one le_rfl
  refine ⟨⟨bit U, fun _ ↦ rfl⟩, fun i ↦ allow_of_mono h base mono i ?_, ?_⟩
  · intro j
    rw [read_tension h base]
    exact bit_diff _ _ _
  · by_contra! zero
    obtain ⟨x, hx⟩ := proper.2.1
    obtain ⟨y, hy⟩ := proper.2.2
    have eq := constant_of_zero h (preserves_tied mono) zero x y
    simp [bit, hx, show y ∉ U from hy] at eq

theorem packed_cuts (m : ℕ) (U : Fin m → Set (Fin v))
    (proper : ∀ r, @UpCut _ (order D G) (U r))
    (osc : ∀ i, ∀ x ∈ occ D G base i, ∀ y ∈ occ D G base i,
      |∑ r, (bit (U r) y - bit (U r) x)| ≤ 1) : m ≤ K := by
  apply h.limit m (fun r ↦ tension G (bit (U r))) (fun r ↦ feasible_bit h base (proper r))
  intro i
  refine ⟨0, ⟨h.zero _, by rw [neg_zero]; exact h.zero _⟩, ?_⟩
  rw [add_zero]
  intro j
  rw [Finset.sum_apply]
  simp only [read_tension h base]
  exact osc i _ (mem_occ _ _ _ _ j) _ (mem_occ _ _ _ _ (j - 1))

theorem cut_bound : @CutLimit _ _ (order D G) (occ D G base) (K + 1) := by
  intro m U proper unique
  refine (packed_cuts h base m U proper ?_).trans (Nat.le_succ _)
  intro i x hx y hy
  have split (r) (ne : bit (U r) y - bit (U r) x ≠ 0) :
      Straddles (occ D G base i) (U r) := by
    by_cases inx : x ∈ U r <;> by_cases iny : y ∈ U r
    · simp [bit, inx, iny] at ne
    · exact ⟨⟨x, hx, inx⟩, y, hy, iny⟩
    · exact ⟨⟨y, hy, iny⟩, x, hx, inx⟩
    · simp [bit, inx, iny] at ne
  by_cases nz : ∃ r, bit (U r) y - bit (U r) x ≠ 0
  · obtain ⟨r, hr⟩ := nz
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · exact bit_diff _ _ _
    intro s _ ne
    exact by_contra fun no ↦ ne (unique i s r (split s no) (split r hr))
  push Not at nz
  simp [nz]

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
