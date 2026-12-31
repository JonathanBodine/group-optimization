import GeneralDeltaChallenges.RepairInterval
import GeneralDeltaIP.RepairMaximum.Results

/-! # A flat interval in the sequence of maximum ranks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem rankAt.lower (h : rankAt U O t s) (le : m ≤ t) : rankAt U O m s := by
  obtain ⟨L,sub,three,large,dim⟩ := h
  exact ⟨L,sub,three,large.lower le,dim⟩

theorem rankAt.bound (h : rankAt U O t s) (lim : Limit U O n) : s ≤ n := by
  obtain ⟨L,sub,three,_,rfl⟩ := h
  exact lim L sub three

theorem cut_step (n k : ℕ) :
    3 * cutoff n k ≤ cutoff n (k+1) ∧
    cutoff n k * 2^markRank n + 2*n ≤ cutoff n (k+1) := by
  rw [cutoff,Nat.mul_add]
  omega

theorem cut_mono (n : ℕ) : Monotone (cutoff n) := by
  apply monotone_nat_of_le_succ
  intro i
  have := (cut_step n i).1
  omega

theorem cut_min (n k : ℕ) : 4*n+4 ≤ cutoff n k :=
  (show 4*n+4 = cutoff n 0 from rfl).le.trans (cut_mono n (Nat.zero_le k))

theorem flatInterval : FlatInterval := by
  intro I _ U O n lim large
  choose r best using fun k ↦ maximumExists U O (cutoff n k)
  have upper (k) : r k ≤ n := (best k).1.bound lim
  have lower (k) (le : k ≤ n) : 1 ≤ r k :=
    (best k).2 1 (large.lower (cut_mono n le))
  have down (k) : r (k+1) ≤ r k :=
    (best k).2 _ ((best _).1.lower (cut_mono n (Nat.le_succ _)))
  by_contra deny
  have strict (k) (lt : k < n) : r (k+1) < r k := by
    apply lt_of_le_of_ne (down k)
    intro eq
    have := cut_min n k
    exact deny ⟨_,_,_,show 2*n+2 ≤ cutoff n k by omega,(cut_step n k).1,(cut_step n k).2,
      lower k lt.le,upper k,best k,eq ▸ best (k+1)⟩
  have descend (k) (le : k ≤ n) : r k + k ≤ n := by
    induction k with
    | zero => exact upper 0
    | succ k ih =>
      have := strict k le
      have := ih (by omega)
      omega
  have := descend n le_rfl
  have := lower n le_rfl
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
