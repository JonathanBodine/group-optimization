import TrimodularIP.Timing.CompressionInput
import TrimodularIP.Reduction.Rank
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBase
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse
import TrimodularIP.Algorithm.Double
import TrimodularIP.SearchCode.TimedTests
import TrimodularIP.SearchCode.Binary

/-! # Short objective in a basis of slack coordinates

A loop count cannot inspect the width of the objective register. We first
shorten the weights on the binary slacks. The interval for the resulting
objective has polynomial logarithmic length with a computable index bound.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

/-- Same greedy row basis as in Timing/ChangeCode, without the normalization imports. -/
def block (A : Mat ℤ m n) (hr : (overQ A).rank = n) :=
  A.submatrix (Greedy.order (overQ A) ∅ hr) id

theorem block_det {A : Mat ℤ m n} (hr : (overQ A).rank = n) : (block A hr).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ),Lattice.Inverse.detCast,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ hr).2

abbrev rank (h : X.Admissible) := rank_of_full h.full

abbrev order (h : X.Admissible) := Greedy.order (overQ X.Q) ∅ (rank h)

abbrev basis (h : X.Admissible) := block X.Q (rank h)

def offset (h : X.Admissible) : Vec ℤ n := X.a ∘ order h

def prices (h : X.Admissible) (w : Vec ℤ n) : Vec ℤ n :=
  (basis h).det • (w ᵥ* (basis h).adjugate)

def reward (h : X.Admissible) (c : Vec ℤ n) : Vec ℤ n := c ᵥ* basis h

def slacks (h : X.Admissible) (x : Vec ℤ n) := offset h + basis h *ᵥ x

theorem slack_bit (h : X.Admissible) (hx : X.Feasible (realVec x)) (i : Fin n) :
    slacks h x i = 0 ∨ slacks h x i = 1 := integer_bit hx (order h i)

theorem prices_eval (h : X.Admissible) (w x : Vec ℤ n) :
    prices h w ⬝ᵥ (basis h *ᵥ x) = (basis h).det ^ 2 * (w ⬝ᵥ x) := by
  rw [prices,smul_dotProduct,← dotProduct_mulVec,mulVec_mulVec,adjugate_mul,
    smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem short_difference (h : X.Admissible) (hn : 0 < n)
    (hx : X.Feasible (realVec x)) (hy : X.Feasible (realVec y)) :
    ∑ j, |(basis h *ᵥ (x-y)) j| < (cutoff n : ℤ) := by
  have hb : basis h *ᵥ (x-y) = slacks h x - slacks h y := by
    rw [mulVec_sub,slacks,slacks,add_sub_add_left_eq_sub]
  rw [hb]
  have hu (j : Fin n) (_ : j ∈ univ) : |(slacks h x - slacks h y) j| ≤ (1 : ℤ) := by
    have := slack_bit h hx j
    have := slack_bit h hy j
    rw [Pi.sub_apply,abs_le]; omega
  refine lt_of_le_of_lt (sum_le_sum hu) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hp : n < cutoff n := by unfold cutoff; nlinarith
  exact_mod_cast hp

theorem order_iff (h : X.Admissible) (hn : 0 < n)
    (hc : Preserves (prices h w) c (cutoff n))
    (hx : X.Feasible (realVec x)) (hy : X.Feasible (realVec y)) :
    reward h c ⬝ᵥ y ≤ reward h c ⬝ᵥ x ↔ w ⬝ᵥ y ≤ w ⬝ᵥ x := by
  have he := hc _ (short_difference h hn hx hy)
  have hd : 0 < (basis h).det ^ 2 := sq_pos_of_ne_zero (block_det _)
  rw [prices_eval,dotProduct_mulVec,dotProduct_sub,dotProduct_sub,
    mul_nonneg_iff_of_pos_left hd,sub_nonneg,sub_nonneg] at he
  exact he

theorem restore (h : X.Admissible) (hn : 0 < n)
    (hc : Preserves (prices h w) c (cutoff n)) {o}
    (ho : X.Optimum (reward h c) o) : X.Optimum w o := by
  cases o with
  | none => exact ho
  | some x => exact ⟨ho.1, fun y hy ↦ (order_iff h hn hc ho.1 hy).mp (ho.2 _ hy)⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
