import GeneralDeltaChallenges.Paper6Packing

/-! # The stable-set certificate of Theorem 15.2 and its loss bound (Claim 15.A) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open GroupSFM.Machine GroupConstrainedIP Stable Paper.S6 Paper.S6.OddPacking
open Stable.WalkLP

/-- Any upper bound on the real packing LP, in particular its optimal value.
Positive-weight rows encode edges and simple odd cycles. -/
def Upper {n : ℕ} (G : Stable.Graph (Fin n)) (w : Fin n → ℤ) (θ : ℝ) :=
  ∀ (m : ℕ) (T : Fin m → Item (Fin n)) (v : Fin m → ℝ), 0 ≤ v →
    (∀ j, v j ≠ 0 → (T j).valid G) →
    (∀ i, ∑ j, (if (T j).visits i then v j else 0) = w i) →
    (∑ j, if (T j).cycle then v j else 0) ≤ θ

def Carving : Prop :=
  ∀ {k n : ℕ} (G : Stable.Graph (Fin n)) (w : Fin n → ℤ),
    (∀ i, ¬ G.adj i i) → Pack G univ k → Supported G univ w →
    ∀ θ, Upper G w θ → ((∑ i, w i : ℤ) : ℝ) - 2 * (alpha G univ w : ℝ) ≤ 16 * k * θ

/-- The first program accepts arbitrary weights. On saturated inputs, the
second program returns the stable set and the sparse certificate together.
It can recover the certificate without being supplied the edge masses. -/
def Weighted : Prop :=
  StrongStable ∧
  ∀ k : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Stable.Graph (Fin n)) (w : Fin n → ℤ),
      (∀ v, ¬ G.adj v v) → Pack G univ k → Supported G univ w →
      Runs q d e n (Stable.input G univ w) fun out ↦
        ∃ (S : Finset (Fin n)) (m : ℕ) (T : Fin m → Item (Fin n)) (x : IP.Fractions m),
          out = .pair ((Numbering.fin n).bits S) (output T x) ∧
          Optimum G univ w S ∧ Certificate G w k T x.val

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
