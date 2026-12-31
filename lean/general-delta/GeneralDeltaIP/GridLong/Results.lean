import GeneralDeltaIP.GridLong.Component
import GeneralDeltaIP.GridJoin.Results
import GeneralDeltaIP.GridDrops.Results

/-! # Forcing a long circuit from the cuts balanced on a sample

Work throughout with all original positions. At each step use a smallest
zero cut containing at least a third of the sample, in the previous such
shore. Thus we need no choices of branch decompositions.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem shorter : Shorter := shorter_of_join joinCircuits

variable {E : Type} [Fintype E] {U : Space E} {W A : Set E} {p : ℕ}

theorem Balanced.long (hp : 1 ≤ p) (many : 3*p ≤ W.ncard) (a : ℕ)
    (bal : Balanced U W p (a^2 + 1)) (zero : cutOrder U A = 0)
    (large : p ≤ (W ∩ A).ncard) : ∃ C ⊆ A, Circuit U C ∧ a < C.ncard := by
  induction a generalizing U A with
  | zero =>
    obtain ⟨B,sub,conn,high⟩ := bal.component (by omega) many zero large
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := W) (t := B))
    obtain ⟨C,c,circ,two,_⟩ := conn.longest (by omega)
    exact ⟨C,c.trans sub,circ,by omega⟩
  | succ a ih =>
    obtain ⟨B,sub,conn,high⟩ := bal.component (by omega) many zero large
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := W) (t := B))
    obtain ⟨C,c,circ,two,best⟩ := conn.longest (by omega)
    by_cases gt : a+1 < C.ncard
    · exact ⟨C,c.trans sub,circ,gt⟩
    have next : Balanced (center U C) W p (a^2+1) := by
      intro S l r
      have loss := Padded.loss U C S
      have le := bal S l r
      rw [add_sq,one_pow,mul_one] at le
      omega
    have z := Nat.eq_zero_of_le_zero ((Capacity.cut_pin U C B).trans_eq conn.1)
    obtain ⟨F,f,cycle,long⟩ := ih next z (by omega)
    have := shorter U C B conn c circ two best F f cycle
    omega

theorem longCircuit : LongCircuit := by
  intro E _ U W p a hp many bal
  obtain ⟨C,_,circ,high⟩ := bal.long hp many a (cutOrder_univ _) (by rw [Set.inter_univ]; omega)
  exact ⟨C,circ,high⟩

end GroupOptimization.GeneralDeltaIP.Grid
