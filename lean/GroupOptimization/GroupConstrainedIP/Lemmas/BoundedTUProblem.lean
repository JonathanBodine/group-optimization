import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.LPData
import Challenges.GroupConstrainedIP.Minimizer

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Lemma 2.1 (Linear programming). Determine LP status.
Return a Farkas multiplier, a point and improving direction, or primal and dual optima,
choosing an optimal vertex whenever one exists. The operation count is polynomial in the
dimensions and supplied matrix-entry bit bound B. Register sizes, including those of the
output fractions, are polynomial in the full input size. -/
theorem linearProgramming :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      Runs q d e (p+n+B) (lpInput A b c B) (LPReply A b.val c.val) := by
  obtain ⟨q,d,e,h⟩ := Certificates.Input.solve
  exact ⟨q,d,e,fun p n B A b c _ ↦ h ⟨p,n,B,A,b,c⟩⟩

/-- Equation (2.1). Distinguish integer vectors in a finite box after clearing the cost. -/
def distinguishingCost {n : ℕ} (l u : Vec ℤ n) (c : Vec ℤ n → ℤ) (x : Vec ℤ n) :=
  let b₀ := 2 + ∑ j, (u j - l j)
  b₀ ^ n * c x + ∑ j, b₀ ^ j.val * (x j - l j)

/- Lemma 2.2, `conformalDecomposition`, is proved in ConformalExpansion so the
proximity and linear programming constructions can both apply it. -/

/-- Lemma 2.3 (Proximity in a TU system). If the prescribed label is attainable, some
labelled optimum differs from the given ordinary optimum by at most m − 1 conformal
circuits, counting repetitions. -/
theorem proximityInTUSystem :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (p n : ℕ) (P : Instance p n G) (x₀ : Vec ℤ n),
      TotallyUnimodular P.T → P.Contains x₀ →
      (∀ y, P.Contains y → evaluate P.c x₀ ≤ evaluate P.c y) → (∃ y, P.Feasible y) →
      ∃ x, P.Correct (.optimal x) ∧ (∀ i, (x i - x₀ i).natAbs ≤ Fintype.card G - 1) ∧
        ∃ k ≤ Fintype.card G - 1, ∃ f : Fin k → Vec ℤ n,
          (∑ i, f i) = x - x₀ ∧ ∀ i, Circuit (kernel P.T) (f i) ∧ ConformalTo (f i) (x - x₀) := by
  intro G _ _ p n P x₀ ht hx hm hy
  obtain ⟨x,hopt,⟨l,hl,he,hf⟩,hb⟩ := Decomposition.proximity P ht ⟨hx,hm⟩ hy
  refine ⟨x,hopt,fun i ↦ ?_,l.length,hl,l.get,?_,fun i ↦ hf _ (l.get_mem i)⟩
  · have hi := hb i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  · rw [← Fin.sum_ofFn, List.ofFn_get,he]

end GroupOptimization.GroupConstrainedIP
