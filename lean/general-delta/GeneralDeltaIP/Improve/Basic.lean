import GeneralDeltaChallenges.Improve

/-! # An epigraph bound on the representatives controls every independent set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {A P U Y : Finset V}
    {w p c : V → ℤ} {m : ℕ} {S : Fin m → Finset V} {Z : Solution V m}

variable {W : ℤ}

omit [Fintype V] in
theorem along (off : ∀ i, i ∉ P → p i = 0)
    {B D : Finset V} (eq : B ∩ P = D ∩ P) : (∑ i ∈ B, p i) = ∑ i ∈ D, p i := by
  have restrict (C : Finset V) : ∑ i ∈ C ∩ P, p i = ∑ i ∈ C, p i := by
    refine sum_subset inter_subset_left ?_
    intro i hi no
    exact off i fun h ↦ no (mem_inter.mpr ⟨hi,h⟩)
  rw [← restrict B,eq,restrict]

theorem Covers.above (rep : Covers G A w P S) (bound : Bound w W P c S Z)
    (sub : Y ⊆ A) (ind : Independent G Y) : (∑ i ∈ Y, adjust w Z i) ≤ height Z := by
  obtain ⟨j,matchP,low⟩ := rep.dominates Y sub ind
  apply le_trans _ (bound.above j)
  simp only [adjust, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  rw [along bound.off matchP]
  exact add_le_add (mul_le_mul_of_nonneg_left low (Int.natCast_nonneg _)) le_rfl

omit [DecidableEq V] in
theorem rate_eq {d : V → ℤ} (matchP : ∀ i ∈ P, c i = d i)
    (off : ∀ i, i ∉ P → p i = 0) : (∑ i, c i*p i) = ∑ i, d i*p i := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ P
  · rw [matchP i h]
  rw [off i h,mul_zero,mul_zero]

end GroupOptimization.GeneralDeltaIP.Stable.Bid
