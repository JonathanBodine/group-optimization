import GeneralDeltaChallenges.RingsTwin
import GeneralDeltaIP.LinkageBarrier.Results

/-! # Finding equally linked rings by sampling at a fixed spacing -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open Linkage
open Terrace (sub)

theorem repeatValue : Repeat := by
  intro g n w t bound
  let pos (i : Fin (w+3)) := n + i.val * (t+1)
  have low (i) : n ≤ pos i := Nat.le_add_right _ _
  have high (i) : pos i ≤ n + span w t :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) n
  have gap (i j) (lt : i < j) : pos i + t < pos j := by
    have le := Nat.mul_le_mul_right (t+1) (show i.val+1 ≤ j.val from lt)
    rw [Nat.add_mul,one_mul] at le
    unfold pos
    omega
  let value (i : Fin (w+3)) : Fin (w+2) :=
    ⟨g (pos i),Nat.lt_succ_of_le (bound _ (low i) (high i))⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt value (by simp)
  have same : g (pos i) = g (pos j) := congrArg Fin.val eq
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨_,_,low i,gap i j lt,high j,same⟩
  exact ⟨_,_,low j,gap j i gt,high i,same.symm⟩

theorem twin : Twin := by
  intro E V _ a b H X Y n w t small
  choose D K P cut routes eq using fun i ↦ exactBarrier (sub a H) (sub b H) X (Y i)
  have bound (i) (lo : n ≤ i) (hi : i ≤ n + span w t) : (K i).ncard ≤ w+1 := by
    obtain ⟨A,B,barrier,size⟩ := small i lo hi
    rw [eq i]
    exact (capacity B (P i) (routes i).1
      (fun S hs ↦ hit _ _ _ _ _ _ barrier S ((routes i).2 S hs))).trans size
  obtain ⟨i,j,lo,gap,hi,same⟩ := repeatValue (fun i ↦ (K i).ncard) n w t bound
  exact ⟨i,j,D i,K i,P j,lo,gap,hi,cut i,routes j,same.trans (eq j),bound i lo (by omega)⟩

end GroupOptimization.GeneralDeltaIP.Rings
