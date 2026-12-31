import GeneralDeltaIP.PinGap.High
import GeneralDeltaIP.MarginalDrops.Results

/-! # Replacing a third of the pins while bounding the remaining gain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Market

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {M : Market V} {b K r : ℕ}
    {W : ℤ} {P D U : Finset V}

private def cutPrice (P : Finset V) (d : V → ℤ) (m : ℤ) (i : V) :=
  if i ∈ P then d i - m else 0

omit [Fintype V] in
private theorem eval (S P : Finset V) (d : V → ℤ) (m : ℤ) :
    M.net (cutPrice P d m) S = M.gain S - (∑ i ∈ S ∩ P, d i) + (↑(S ∩ P).card : ℤ)*m := by
  unfold net cutPrice
  rw [charge S P (fun i ↦ d i - m),sum_sub_distrib,sum_const,nsmul_eq_mul]
  omega

private theorem drop_cap (h : M.Rules b W) {d : V → ℤ}
    (pos : ∀ i ∈ P, 0 < d i ∧ d i ≤ W)
    (bound : ∀ U, M.C U → M.gain U ≤ M.left P + ∑ i ∈ U ∩ P, d i) :
    M.left (P \ D) ≤ M.left P + ∑ i ∈ D ∩ P, d i := by
  obtain ⟨S,hS,sep,eq⟩ := h.left_witness (P \ D)
  have sub : S ∩ P ⊆ D ∩ P := by
    intro i hi
    obtain ⟨left,right⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨Classical.byContradiction fun no ↦
      disjoint_left.mp sep left (mem_sdiff.mpr ⟨right,no⟩),right⟩
  rw [← eq]
  refine (bound S hS).trans (add_le_add le_rfl ?_)
  exact sum_le_sum_of_subset_of_nonneg sub fun i hi _ ↦ (pos i (mem_inter.mp hi).2).1.le

/-- The competing feasible change must meet many old pins. -/
theorem share (h : M.Rules b W) (none : ¬ M.pins K) (nogap : ¬ M.gap W K)
    (min : M.Minimal K P) :
    ∃ D, M.F D ∧ P.card ≤ 3 * (D ∩ P).card + 2 ∧
      M.left (P \ D) - M.gain D ≤ (K + 1 : ℤ) * M.left P := by
  obtain ⟨d,pos,bound,U,hU,sub,eq⟩ := marginalDrops M h P min
  have cap := h.left_le P
  have win := pinned_pos h none min.1.1
  let p := cutPrice P d (M.left P)
  have low (i) : |p i| ≤ 2*W := by
    unfold p cutPrice
    rw [abs_le]
    split
    · next hi => have := pos i hi; omega
    omega
  obtain ⟨D,f,le⟩ := respond nogap min.1.1 (p := p) (fun i hi ↦ ite_eq_right hi) low hU
  unfold p at le
  rw [eval,eval,inter_eq_right.mpr sub,eq] at le
  have upper := bound D (h.real f)
  refine ⟨D,f,?_,?_⟩
  · have prod : ((P.card : ℤ) + 1) * M.left P ≤ (3 * (↑(D ∩ P).card : ℤ) + 3) * M.left P := by
      linarith only [le,upper]
    have := le_of_mul_le_mul_right prod win
    omega
  have size : ((D ∩ P).card : ℤ) ≤ K := by
    exact_mod_cast (card_le_card inter_subset_right).trans min.1.1
  have nonneg := mul_nonneg (Int.natCast_nonneg P.card) win.le
  have extra := mul_le_mul_of_nonneg_right size win.le
  have lowcap := drop_cap (D := D) h pos bound
  linarith only [lowcap,extra,win,nonneg,le]

end GroupOptimization.GeneralDeltaIP.Stable.Market
