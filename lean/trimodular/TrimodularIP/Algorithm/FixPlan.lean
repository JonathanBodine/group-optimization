import TrimodularIP.Algorithm.QueryPlan
import TrimodularIP.Algorithm.FixAll

/-!
# Threshold queries for successive bit fixing

The oracle supplies the same threshold and trial parameter at every node.
Only the current modified box depends on earlier answers.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Finset
open scoped Classical

variable {ι : Type} {n : ℕ}

/-- Skip fixed rows. Otherwise test the zero choice once, then proceed
with that choice on success and with the complementary row on failure. -/
def fixListPlan (X : UnitBox ι n) : List ι → QueryPlan (UnitBox ι n) (UnitBox ι n)
  | [] => .done X
  | i :: L =>
    if i ∈ X.fixed then fixListPlan X L
    else .ask (X.fixRow i false) fun answer ↦ fixListPlan (X.fixRow i (!answer)) L

theorem fixListPlan_run (X : UnitBox ι n) (L : List ι)
    (test : UnitBox ι n → ℤ → ℕ → Bool) (t : ℤ) (T : ℕ) :
    (fixListPlan X L).run (fun Y ↦ test Y t T) = fixList test t T X L := by
  induction L generalizing X with
  | nil => rfl
  | cons i L ih =>
    change _ = fixList test t T (fixNext test t T X i) L
    by_cases hi : i ∈ X.fixed
    · rw [fixListPlan, ite_eq_left hi, fixNext, ite_eq_left hi, ih]
    · rw [fixListPlan, ite_eq_right hi, QueryPlan.run, fixNext, ite_eq_right hi, ih]

theorem fixListPlan_depth (X : UnitBox ι n) (L : List ι) :
    (fixListPlan X L).depth ≤ L.length := by
  induction L generalizing X with
  | nil => exact le_rfl
  | cons i L ih =>
    rw [fixListPlan, List.length_cons]
    split
    · exact (ih X).trans (Nat.le_succ _)
    · rw [QueryPlan.depth]
      exact Nat.succ_le_succ (max_le (ih _) (ih _))

variable [Fintype ι]

def fixAllPlan (X : UnitBox ι n) : QueryPlan (UnitBox ι n) (UnitBox ι n) :=
  fixListPlan X univ.toList

theorem fixAllPlan_run (X : UnitBox ι n)
    (test : UnitBox ι n → ℤ → ℕ → Bool) (t : ℤ) (T : ℕ) :
    (fixAllPlan X).run (fun Y ↦ test Y t T) = fixAll test t T X :=
  fixListPlan_run X univ.toList test t T

theorem fixAllPlan_depth (X : UnitBox ι n) :
    (fixAllPlan X).depth ≤ Fintype.card ι := by
  simpa [fixAllPlan] using fixListPlan_depth X univ.toList

end GroupOptimization.TrimodularIP.UnitBox
