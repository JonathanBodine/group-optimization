import GeneralDeltaIP.MarginalDrops.Chain

/-! # Every pin of a smallest minimizer has a positive drop -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Market
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {K : ℕ}

theorem Market.Minimal.erase_lt {P : Finset V} (minim : M.Minimal K P) {i : V} (mem : i ∈ P) :
    M.left P < M.left (P.erase i) := by
  have less := card_lt_card (erase_ssubset mem)
  by_contra! le
  have best : M.Best K (P.erase i) :=
    ⟨less.le.trans minim.1.1, fun Q hq ↦ le.trans (minim.1.2 Q hq)⟩
  exact less.not_ge (minim.2 _ best)

theorem marginalDrops : MarginalDrops := by
  intro V _ _ M b K W rules P minim
  obtain ⟨d, upper, bound, total⟩ := rules.chain P
  have pos (i) (mem : i ∈ P) : 0 < d i := by
    have strict := minim.erase_lt mem
    have one := bound {i}
    rw [sdiff_singleton_eq_erase, inter_eq_left.mpr (singleton_subset_iff.mpr mem),
      sum_singleton] at one
    omega
  have gain (U : Finset V) (hc : M.C U) : M.gain U ≤ M.left P + ∑ i ∈ U ∩ P, d i := by
    have sep : Disjoint U (P \ U) := disjoint_left.mpr fun _ hu hm ↦ (mem_sdiff.mp hm).2 hu
    exact (le_left hc sep).trans (bound U)
  refine ⟨d, fun i hi ↦ ⟨pos i hi, upper i hi⟩, gain, ?_⟩
  obtain ⟨U, hc, _, eq⟩ := rules.left_witness ∅
  refine ⟨U, hc, ?_, eq.trans total⟩
  intro i hi
  by_contra miss
  have loss : 0 < ∑ j ∈ P \ (U ∩ P), d j := by
    exact sum_pos (fun j hj ↦ pos j (mem_sdiff.mp hj).1) ⟨i, by simp [hi, miss]⟩
  rw [sum_sdiff_eq_sub inter_subset_right] at loss
  have limit := gain U hc
  omega

end GroupOptimization.GeneralDeltaIP.Stable
