import Mathlib

/-! # The average degree in Lemma 8.7 -/
set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.LocalCounting
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]

def nbr (G : SimpleGraph ι) (v : ι) := univ.filter (G.Adj v)

@[simp] theorem mem_nbr {G : SimpleGraph ι} {v x : ι} :
    x ∈ nbr G v ↔ G.Adj v x := by simp [nbr]

def meanDegree (G : SimpleGraph ι) : ℝ :=
  (∑ v, ((nbr G v).card : ℝ)) / Fintype.card ι

end GroupOptimization.TrimodularIP.LocalCounting
