import GroupOptimization.Minimization.Bounds
import Challenges.GroupConstrainedIP.IntegerData

/-! # Word counts for encoded input data -/

namespace GroupOptimization.GroupSFM.Machine.WordCost

variable {Ω : Type*} {N n : Ω → ℕ}

theorem pair {x y : Ω → Value} (hx : Time N (fun u ↦ (x u).words))
    (hy : Time N (fun u ↦ (y u).words)) :
    Time N (fun u ↦ (Value.pair (x u) (y u)).words) :=
  (hx.add hy).add (.const 1)

theorem vec {v : ∀ u, Fin (n u) → Value} (hn : Time N n)
    (h : Time (fun i : Steps n ↦ N i.1) (fun i ↦ (v i.1 i.2).words)) :
    Time N (fun u ↦ (Value.vec (n u) (v u)).words) :=
  ((Small.sum (f := fun u j ↦ (v u j).words) h hn).add hn).add (.const 1)

theorem fractions {z : ∀ u, IP.Fractions (n u)} (hn : Time N n) :
    Time N (fun u ↦ (Value.fractions (z u)).words) :=
  pair (vec hn (.const 1)) (vec hn (.const 1))

theorem index {j : ∀ u, Fin (n u)} (hn : Time N n) :
    Time N (fun u ↦ (Value.idx (j u).val).words) :=
  hn.mono fun u ↦ (j u).isLt

end GroupOptimization.GroupSFM.Machine.WordCost
