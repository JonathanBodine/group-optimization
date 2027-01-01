import GeneralDeltaIP.Paper6.BalanceShortCode
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictStart

/-! # Word counts and polynomial register widths after compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

open Certificates RationalTape TrimodularIP.Program TrimodularIP.Margin
open OAI.Optimization.LinearProgramming.Lattice

namespace Task

variable (J : Task)

theorem menu_words : (menus J.T J.L.e).words ≤
    (∑ i, (J.T i).size) * (J.L.m + 12) + J.s + 1 := by
  rw [menus,Value.words,sum_mul]
  refine Nat.add_le_add_right (Nat.add_le_add_right (sum_le_sum fun i _ ↦ ?_) _) _
  rw [Menu.input,Value.words]
  have le (j) : (Value.pair (.integerVector ((J.T i).q j))
      (.pair (.groupIndex J.L.e ((J.T i).h j)) (.rat ((J.T i).c j)))).words ≤ J.L.m + 10 := by
    have h := (J.L.e.symm ((J.T i).h j)).isLt
    simp only [Value.integerVector,Value.words,Value.rats_words,Value.groupIndex]
    omega
  have h := sum_le_sum (s := univ) fun j _ ↦ le j
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have live := J.live i
  rw [Nat.mul_add] at h ⊢
  omega

theorem path_words : (paths J.A).words =
    J.s * (3*(J.n + J.n + 1) + 3 + 1) + J.s + 1 := by
  simp only [paths,Value.words,Value.integerMatrix,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem words {Ω : Type} {N : Ω → ℕ} {A : Ω → Task}
    (h : Time N (fun i ↦ (A i).size)) : Time N (fun i ↦ (A i).input.words) := by
  have n : Time N (fun i ↦ (A i).n) := h.mono fun i ↦ by unfold size; omega
  have s : Time N (fun i ↦ (A i).s) := h.mono fun i ↦ by unfold size; omega
  have m : Time N (fun i ↦ (A i).L.m) := h.mono fun i ↦ by unfold size; omega
  have t : Time N (fun i ↦ ∑ j, ((A i).T j).size) := h.mono fun i ↦ by unfold size; omega
  have grp := (((m.mul (((m.mul m).add m).add (.const 1))).add m).add (.const 1)).add
    (m.add (.const 3))
  have xy := (n.add n).add (.const 1)
  have path := ((s.mul ((((Small.const 3).mul xy).add (.const 3)).add (.const 1))).add s).add (.const 1)
  have menu := ((t.mul (m.add (.const 12))).add s).add (.const 1)
  refine ((((grp.add path).add menu).add xy).add (.const 20)).mono fun i ↦ ?_
  have a := (A i).menu_words
  have b := (A i).path_words
  have c := labelWords (A i).L
  simp only [input,Value.words,Value.integerVector,Value.rats_words]
  omega

theorem abs_width {x : ℤ} {m : ℕ} (h : |x| ≤ m) : ratSize (x : ℚ) ≤ m + 2 := by
  rw [← Int.natCast_natAbs] at h
  have le : x.natAbs ≤ m := by exact_mod_cast h
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
  have := Nat.size_le_self x.natAbs
  omega

def bits (g : ℕ) := 5 + J.width + J.radius + (J.scale g).size +
  radixWidth J.entries (J.cutoff g) * J.entries

theorem short_width {p g} (ok : Valid J.A J.T p) :
    (J.short g).input.width ≤ J.bits g := by
  let B := J.bits g
  have key (i j) : (Value.integerVector ((J.menu g i).q j)).width ≤ B :=
    Value.rats_width fun k ↦ (abs_width (J.key_small g ok i j k)).trans
      (by unfold B bits; omega)
  have price (i j) : ratSize (((J.menu g i).c j : ℤ) : ℚ) ≤ B := by
    have low := Nat.size_le.mpr ((rounded_spec J.prices J.entries_pos
      (show 0 < J.cutoff g from Nat.succ_pos _)).1 (J.idx i j))
    change (J.raw g (J.idx i j)).natAbs.size ≤ _ at low
    change ratSize (((J.scale g : ℤ) * (J.raw g (J.idx i j)) : ℤ) : ℚ) ≤ B
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,Int.natAbs_mul,Int.natAbs_natCast,
      show Nat.size 1 = 1 by decide]
    have := Nat.size_mul_le (J.scale g) (J.raw g (J.idx i j)).natAbs
    unfold B bits
    omega
  have ms : (menus (J.menu g) J.L.e).width ≤ B := by
    rw [menus,Value.width]
    refine Finset.sup_le_iff.mpr fun i _ ↦ ?_
    rw [Menu.input,Value.width]
    refine Finset.sup_le_iff.mpr fun j _ ↦ ?_
    rw [Value.width,Value.width,Value.groupIndex,Value.width,Value.width]
    exact max_le (key i j) (max_le (Nat.zero_le _) (price i j))
  have group : J.L.input.width = 0 := by
    simp [Labelling.input,Value.width,Value.fixedTable,Value.labels,Value.groupIndex]
  have pa : (paths J.A).width ≤ B := by
    rw [paths,Value.width]
    refine Finset.sup_le_iff.mpr fun i _ ↦ ?_
    rw [Value.integerMatrix,Value.width]
    exact Finset.sup_le_iff.mpr fun j _ ↦ Value.rats_width fun k ↦
      (abs_width (m := 1) (by simpa [pathMatrix] using pin_small (J.A i j) k)).trans
        (by unfold B bits; omega)
  have dd : (Value.integerVector J.shifted).width ≤ B := by
    apply Value.rats_width
    intro i
    refine (abs_width (m := J.radius) ?_).trans (by unfold B bits; omega)
    rw [abs_le]
    unfold shifted clip
    omega
  have seed : ratSize 1 = 3 := by decide
  simp only [input,short,Value.width,group,seed]
  exact max_le (max_le (Nat.zero_le _) (by unfold bits; omega))
    (max_le (Nat.zero_le _) (max_le pa (max_le ms dd)))

end Task
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
