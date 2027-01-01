import GeneralDeltaChallenges.Paper6Order
import GeneralDeltaIP.FlowOrder.Results

/-! # Explicit scales for median splitting followed by the suffix sweep -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


variable {n : ℕ} {d : Space n} {A B X Y : Finset (Fin n)} {k l r t C : ℕ}
    {T : Trace d} {a : ℚ}

def blocks (C : ℕ) := 96*C + 1
def cost (C : ℕ) := 28*C + 1
def splits (C : ℕ) := 2*depth C * blocks C
def nesting (C : ℕ) := splits C + 2 * blocks C + 8
def budget (C r : ℕ) := 2*(splits C * cost C + blocks C) + 1 + r * cost C

def granule (k : ℕ) : ℚ := (1/32) / 2^k

theorem tiny (C) : granule (depth C) ≤ 1/16 := by
  have h : (1 : ℚ) ≤ 2^(depth C) := one_le_pow₀ (by norm_num)
  unfold granule
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem short (pos : 1 ≤ C) : (blocks C : ℚ) * (4*granule (depth C)) < 1/16 := by
  have h : (C : ℚ) ≤ 2^Nat.clog 2 C := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) C
  have one : (1 : ℚ) ≤ C := by exact_mod_cast pos
  unfold granule blocks depth
  rw [pow_add]
  push_cast
  field_simp
  linarith

theorem enough (pos : 1 ≤ C) : budget C (splits C) ≤ limit C := by
  have b : blocks C ≤ 97*C := by unfold blocks; omega
  have c : cost C ≤ 29*C := by unfold cost; omega
  have d : 1 ≤ depth C := by unfold depth; omega
  have k : 1 ≤ C^2 * depth C := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have j : C ≤ C^2 * depth C := by
    calc
      _ ≤ C^2 := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ d
  have le : splits C * cost C ≤ 2*depth C * (97*C) * (29*C) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ b) c
  unfold budget limit
  linarith

theorem step (r : ℕ) : budget C (r+1) = budget C r + cost C := by
  unfold budget
  ring

theorem all_blocks (time : T.t T.last ≤ 3*C) (j) (hj : j ≤ T.last) :
    T.block j < blocks C := by
  apply (Nat.floor_lt (by linarith [T.nonneg j] : 0 ≤ 32*T.t j)).mpr
  unfold blocks
  push_cast
  linarith [T.mono hj]

theorem radius (time : T.t T.last ≤ 3*C) (b : Bool) (u : Fin n) :
    ∃ r : ℚ, 1/32 ≤ r ∧ r ≤ 1/4 ∧ T.changes (ball d b u r) ≤ cost C := by
  let l i := if b then d.dist u (T.x i) else d.dist (T.x (i+1)) u
  let h i := if b then d.dist u (T.x (i+1)) else d.dist (T.x i) u
  let w i := T.t (i+1) - T.t i
  let f := fun x : ℚ ↦ 2*(x + 13/32)/7
  have le (i) (_ : i ∈ range T.last) : 0 ≤ (2/7)*w i ∧ f (h i) - f (l i) ≤ (2/7)*w i := by
    have e : d.dist (T.x i) (T.x (i+1)) ≤ w i := T.cost i (i+1) (by omega)
    refine ⟨mul_nonneg (by norm_num) ((d.nn ..).trans e),?_⟩
    cases b <;> simp only [f,l,h,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith [d.tri u (T.x i) (T.x (i+1)),d.tri (T.x i) (T.x (i+1)) u]
  obtain ⟨v,lo,hi,ok⟩ := average (range T.last) (fun i ↦ f (l i)) (fun i ↦ f (h i))
    (fun i ↦ (2/7)*w i) (14*C) le (by
      unfold w
      rw [← mul_sum,sum_range_sub,T.start]
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) C])
  let r := 7*v/2 - 13/32
  refine ⟨r,by unfold r; linarith,by unfold r; linarith,?_⟩
  let err := fun i ↦ if f (l i) ≤ v ∧ v < f (h i) then 1 else 0
  have total : (∑ i ∈ range T.last, err i) ≤ 14*C := by simpa [err] using ok
  refine (T.one_side _ b err ?_).trans (by unfold cost; omega)
  intro i _ a c
  have z : l i ≤ r ∧ r < h i := by
    cases b <;> simp [ball,l,h] at * <;> grind
  have z' : f (l i) ≤ v ∧ v < f (h i) := by
    unfold f
    unfold r at z
    constructor <;> linarith
  simp [err,z']

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
