import GeneralDeltaChallenges.FlowPacking

/-!
# Supports of binary circulations

Each selected arc contributes positive inflow at its head. Balance gives
a selected outgoing arc there, even at a loop. The load on a label is
exactly the weighted sum of the corresponding binary coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

variable {N h : ℕ} {F : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ}

/-- The labels selected by a word. -/
def used (x : Fin N → ℤ) := univ.filter (fun i ↦ x i ≠ 0)

theorem flow_live {V : Type} [DecidableEq V] {tail head : Fin N → V}
    (flow : FlowSystem tail head T) {x : Fin N → ℤ} (hx : PositiveWord T F x) :
    Live (consecutive tail head F) (used x) := by
  obtain ⟨supp, bits, ker, ne⟩ := hx
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
  refine ⟨⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩, ?_⟩
  intro i hi
  have nz := (mem_filter.mp hi).2
  have one : x i = 1 := (bits i).resolve_left nz
  have pos : 0 < ∑ j, if tail j = head i then x j else 0 := by
    rw [(flow x bits).mp ker (head i)]
    refine sum_pos' (fun j _ ↦ ?_) ⟨i, mem_univ _, by simp [one]⟩
    exact ite_nonneg (by have := bits j; omega) le_rfl
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  split at hj
  · exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, by_contra fun h ↦ nz (supp i h),
      (‹tail j = head i›).symm⟩
  · exact (hj rfl).elim

theorem support_load {ι : Type} [Fintype ι] {f : ι → Fin N → ℤ} {w : ι → ℝ}
    (words : ∀ i, PositiveWord T F (f i))
    (cap : ∀ i, ∑ j, w j * (f j i : ℝ) ≤ 1) : Load (fun i ↦ used (f i)) w 1 := by
  intro i
  refine le_of_eq_of_le (sum_congr rfl ?_) (cap i)
  intro j _
  rcases (words j).2.1 i with h | h <;> simp [used, h]

end GroupOptimization.GeneralDeltaIP.Packing
