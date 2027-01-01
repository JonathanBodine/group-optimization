import GeneralDeltaIP.Paper6.PotentialCover

/-! # Conformal level moves between an integer point and a half-grid point -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {a b : ℤ} {n : ℕ}

def hop (a : ℤ) (r : ℕ) : ℤ :=
  if 2*(r+1 : ℤ) ≤ a then 1 else if 2*(r+1 : ℤ) ≤ -a then -1 else 0

def take (S : Finset ℕ) (a : ℤ) : ℤ := ∑ r ∈ S, hop a r

theorem hopMono (h : a ≤ b) (r : ℕ) : hop a r ≤ hop b r := by
  unfold hop
  split_ifs <;> omega

theorem takeMono (S : Finset ℕ) (h : a ≤ b) : take S a ≤ take S b :=
  sum_le_sum fun r _ ↦ hopMono h r

theorem takeNeg (S : Finset ℕ) (a : ℤ) : take S (-a) = -take S a := by
  unfold take
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold hop
  split_ifs <;> omega

theorem takeZero (S : Finset ℕ) : take S 0 = 0 := by
  have h := takeNeg S 0
  rw [neg_zero] at h
  omega

theorem takeRange (k : ℕ) (a : ℤ) :
    take (range k) a = (min k (a/2).toNat : ℕ) - ((min k (-a/2).toNat : ℕ) : ℤ) := by
  have pos (v : ℤ) : (∑ r ∈ range k, if 2*(r+1 : ℤ) ≤ v then (1:ℤ) else 0)
      = (min k (v/2).toNat : ℕ) := by
    have e : (range k).filter (fun r : ℕ ↦ 2*(r+1 : ℤ) ≤ v) = range (min k (v/2).toNat) := by
      ext r
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [sum_boole,e,card_range]
  unfold take
  rw [← pos a,← pos (-a),← sum_sub_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  unfold hop
  split_ifs <;> omega

theorem takeDiff (S : Finset ℕ) (a b : ℤ) :
    2 * (take S a - take S b) ≤ max 0 (a-b+1) := by
  rcases le_total a b with h|h
  · have := takeMono S h
    omega
  let k := S.sup id + 1
  have sub : S ⊆ range k := fun r hr ↦ mem_range.mpr (Nat.lt_succ_of_le
    (show id r ≤ S.sup id from le_sup (f := id) hr))
  have le : take S a - take S b ≤ take (range k) a - take (range k) b := by
    unfold take
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg sub fun r _ _ ↦ sub_nonneg.mpr (hopMono h r)
  rw [takeRange,takeRange] at le
  omega

theorem shiftLaw (S : Finset ℕ) {x t B : ℤ} (hx : x ≤ B) (ht : t ≤ 2*B) :
    let u := take S (2*x-t)
    x - u ≤ B ∧ t + u ≤ 2*B := by
  have l := takeDiff S 0 (2*x-t)
  have r := takeDiff S (2*x-t) 0
  rw [takeZero] at l r
  dsimp
  omega

theorem pairLaw (S : Finset ℕ) {x y t u B : ℤ} (hx : x+y ≤ B) (ht : t+u ≤ 2*B) :
    let v := take S (2*x-t) + take S (2*y-u)
    x+y - v ≤ B ∧ t+u + v ≤ 2*B := by
  have l := takeDiff S (-(2*y-u)) (2*x-t)
  have r := takeDiff S (2*x-t) (-(2*y-u))
  rw [takeNeg] at l r
  dsimp
  omega

def moves (x t : Fin n → ℤ) (S : Finset ℕ) (i : Fin n) := take S (2*x i-t i)

def layer (x t : Fin n → ℤ) (r : ℕ) (i : Fin n) := hop (2*x i-t i) r

theorem sum_moves (x t : Fin n → ℤ) (S : Finset ℕ) :
    ∑ r ∈ S, layer x t r = moves x t S := by
  ext
  simp [Finset.sum_apply,moves,take,layer]

theorem moves_lit (x t : Fin n → ℤ) (S : Finset ℕ) (i : Literal (Fin n)) :
    atLit (moves x t S) i = take S (2 * atLit x i - atLit t i) := by
  unfold atLit act moves
  split
  · rfl
  rw [show 2 * -x i.1 - -t i.1 = -(2*x i.1-t i.1) by ring,takeNeg]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
