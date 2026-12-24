import TrimodularIP.Reduction.Rank
import TrimodularIP.Reduction.Working

/-!
# Certified LP preprocessing in Proposition 2.3 Step 2

This uses the same machine and the same run bounds as Paper II's Lemma
11.2 at determinant bound three over the one-element group.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ}

/-- In the two feasible cases the same output carries a rational working
vertex and, where necessary, the integer improving direction. -/
inductive Prepared (M : Mat ℤ m n) (b : Vec ℤ m) (w : Vec ℤ n) : Value → Prop
  | infeasible (h : ∀ x, ¬ M *ᵥ x ≤ b) :
    Prepared M b w (.pair (LinearReply.infeasible (n := n)).encode (.bit false))
  | optimal (x v : Fractions n) (hv : Proximity M b w v.val) :
    Prepared M b w (.pair (LinearReply.optimal x).encode (.fractions v))
  | unbounded (x d v : Fractions n) (z : Vec ℤ n) (hv : Proximity M b 0 v.val)
      (hz : M *ᵥ z ≤ 0) (hw : 0 < w ⬝ᵥ z) :
    Prepared M b w (.pair (LinearReply.unbounded x d z).encode (.fractions v))

theorem preprocess :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (M : Mat ℤ m n) (b : Vec ℤ m) (w : Vec ℤ n),
      Full M → (∀ f, |orderedDet M f| ≤ 3) →
      Runs q d e (m+n+1) (request M b w).input (Prepared M b w) := by
  obtain ⟨q,hq⟩ := proximityInColumnSpace 3 (by decide)
  obtain ⟨d,e,he⟩ := hq Unit
  refine ⟨q,d,e,?_⟩
  intro m n M b w hf hm
  obtain ⟨t,out,h₁,h₂,h₃,h₄,a,ha,hb⟩ := he (request M b w) (AddEquiv.refl _)
    (rank_of_full hf) (rank_minors hf hm)
  refine ⟨t,out,h₁,h₂,h₃,h₄,?_⟩
  rcases hb with ⟨rfl,rfl⟩|⟨v,rfl,hv⟩
  · exact .infeasible (no_integer ha)
  cases a with
  | infeasible =>
    have hh := LP.real_feasible (A := M) hv.1.1
    rw [LP.cast_int] at hh
    exact (ha _ hh).elim
  | optimal x =>
    change WorkingVertex (request M b w) 3 (integers (-w)).val v at hv
    rw [neg_val] at hv
    exact .optimal x v (from_working hv)
  | unbounded x d z =>
    have h0 : WorkingVertex (request M b w) 3 (-intVec ℚ (0 : Vec ℤ n)) v := by
      have he0 : -intVec ℚ (0 : Vec ℤ n) = 0 := by ext; simp
      rw [he0]
      exact hv
    obtain ⟨hz,hc⟩ := integral_improvement (A := M) (b := b)
      (c := (integers (-w)).val) (d := z) ha.1 ha.2.2.2.1
    rw [neg_val,eval_neg,neg_lt_zero] at hc
    exact .unbounded x d v z (from_working h0) hz (by exact_mod_cast hc)

end GroupOptimization.TrimodularIP.Short
