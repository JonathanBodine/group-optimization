import GeneralDeltaIP.AstraWalks.Rounding

/-! # The deterministic threshold sweep, one step per input vertex -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

namespace Price

open GroupSFM GroupSFM.Machine

variable {J : Job} (P : Price J.graph)

def pick (s : Stage (Fin J.n)) (v : Fin J.n) := Machine.pick (P.breakpoint v (s.free J.graph))

def block (s : Stage (Fin J.n)) (v : Fin J.n) := P.ball v (P.score v (P.pick s v))

def update (s : Stage (Fin J.n)) (v : Fin J.n) := P.advance v s (P.block s v)

theorem good (s : Stage (Fin J.n)) (v : Fin J.n) : P.Good (s.free J.graph) v (P.block s v) :=
  Machine.pick_spec (P.breakpoint v (s.free J.graph))

def sweep : ℕ → Stage (Fin J.n)
  | 0 => ⟨∅,∅⟩
  | i+1 => if h : i < J.n then P.update (sweep i) ⟨i,h⟩ else sweep i

theorem sweep_succ (i : Fin J.n) : P.sweep (i.val+1) = P.update (P.sweep i.val) i := by
  rw [sweep,dite_eq_left i.isLt]

theorem hit (i : ℕ) (v : Fin J.n) (lt : v.val < i) : v ∈ (P.sweep i).fixed := by
  induction i with
  | zero => omega
  | succ j ih =>
    rw [sweep]
    split
    next u =>
      simp only [update,advance,mem_union]
      rcases Nat.le_of_lt_succ lt |>.eq_or_lt with e|e
      · exact Or.inr (show v ∈ P.block (P.sweep j) ⟨j,u⟩ by
          have eq : v = ⟨j,u⟩ := Fin.ext e
          rw [eq]
          exact (P.good ..).1)
      exact Or.inl (ih e)
    exact ih (by omega)

theorem invariant (k : ℕ) (cost : P.weight univ ≤ 8*k*P.p) (i : ℕ) :
    Legal (P.sweep i) ∧ P.Bound (P.sweep i) k := by
  induction i with
  | zero => simp [Bound,sweep,spent,Stage.free,Legal]
  | succ j ih =>
    rw [sweep]
    split
    next u =>
      exact ⟨P.keeps _ _ ih.1,P.next cost ih.1 ih.2 (P.good _ _)⟩
    exact ih

theorem result (k : ℕ) (cost : P.weight univ ≤ 8*k*P.p) :
    (unsatisfied J.graph (P.sweep J.n).sign).card ≤ balanceCost k :=
  P.finish cost (eq_univ_of_forall fun i ↦ P.hit J.n i i.isLt) (P.invariant k cost J.n).2

end Price
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
