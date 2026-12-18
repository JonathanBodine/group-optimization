module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Lemmas.PackingData

/-!
# Theorem 8.1. Packings or vertex lengths
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Toll

open GainGraphs Finset
open scoped Classical

universe u v w

variable {V : Type u} {E : Type v} {G : Type w} [AddCommGroup G]

/-- For every representative r in Theorem 8.1, some packing in S has gain in r + H. -/
def Full (D : GainMultidigraph V E G) (H : AddSubgroup G) (S : Finset E) :=
  ∀ r, ∃ P : CyclePacking D, P.totalGain - r ∈ H ∧ ∀ e ∈ uses P, e ∈ S

variable [Fintype V]

/-- Alternative (ii) of Theorem 8.1 charges repeated arcs repeatedly. Maximality of L is imposed
separately by IsCoatom. -/
def Lengths (D : GainMultidigraph V E G) (H : AddSubgroup G) (c : E → ℚ) (a : ℚ)
    (b : ℕ) (L : AddSubgroup G) (y : V → ℚ) : Prop :=
  H ≤ L ∧ L ≠ ⊤ ∧ ChargesWalks D c a b L y

end Toll

namespace NetworkOpt

/-- Theorem 8.1 supplies a directed multigraph, costs, scale and subgroup. -/
structure Test (G : Type*) [AddCommGroup G] (n e : ℕ) extends PricedGraph G n e where
  a : ℚ
  H : AddSubgroup G

end NetworkOpt

namespace GroupConstrainedIP

open GroupSFM.Machine NetworkOpt IP

/-- Theorem 8.1 appends the numerator and positive denominator of the scale and the mask of H to
the labelled graph. -/
def tollInput {G : Type} [AddCommGroup G] {n e k : ℕ} (g : Fin k ≃ G)
    (T : Test G n e) (u : ℤ) (v : ℕ) : Value :=
  .pair (.pricedGraph g T.toPricedGraph)
    (.pair (.pair (.rat u) (.rat v)) (subgroupInput g T.H))

/-- Theorem 8.1 (i). A false tag selects an arc mask. Count each selected arc once.
The field paired with the mask is unused. -/
def PackingReply {G : Type} [AddCommGroup G] {n e : ℕ} (T : Test G n e)
    (m factor : ℕ) (out : Value) : Prop :=
  ∃ S aux, out = .pair (.bit false) (.pair (.mask S) aux) ∧
    (∑ i ∈ S, T.price.val i) ≤ ((2^m * factor : ℕ) : ℚ) * T.a ∧ Toll.Full T.D T.H S

/-- Theorem 8.1 (Packings or vertex lengths).
Fix m ≥ 2. For a finite directed multigraph with nonnegative costs, labels in a finite abelian
group of order at most m and scale a > 0, find a subgraph of cost at most 2ᵐΞ₁a realizing every
coset of H, or a maximal proper subgroup L containing H and nonnegative vertex lengths of sum
at most Ξ₂ charging each closed walk of gain outside L at least one.
The first part gives the deterministic strongly polynomial algorithm for fixed m.
For Claim 9.B one program also works for every admissible m and κ, with the factors of (F.1),
computable degrees and explicit numerators and positive denominators for the lengths. -/
theorem vertexLengths :
    (∃ costFactor budget : ℕ → ℕ, Computable costFactor ∧ Computable budget ∧
      ∀ m, 2 ≤ m → 0 < costFactor m ∧ 0 < budget m ∧ ∃ (p : ICode) (d b : ℕ),
      ∀ {n e k : ℕ} (G : Type) [AddCommGroup G] (g : Fin k ≃ G)
        (T : Test G n e) (u : ℤ) (v : ℕ),
        k ≤ m → 0 ≤ T.price.val → 0 < T.a → 0 < v → (u : ℚ) / v = T.a →
        Runs p d b (n + e) (tollInput g T u v) fun out ↦
          PackingReply T m (costFactor m) out ∨
          ∃ L y, out = withResult (.pair (subgroupInput g L) (.rats y)) ∧
            IsCoatom L ∧ Toll.Lengths T.D T.H T.price.val T.a (budget m) L y) ∧
    (∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      ∀ {n e k : ℕ} (G : Type) [AddCommGroup G] (g : Fin k ≃ G)
        (T : Test G n e) (u : ℤ) (v : ℕ),
        k ≤ m → 0 ≤ T.price.val → 0 < T.a → 0 < v → (u : ℚ) / v = T.a →
        let input := packingInput m κ (tollInput g T u v)
        Runs q (time (m,κ)) (bits (m,κ)) (n + e) input fun out ↦
          PackingReply T m (Ξ₁ m κ) out ∨
          ∃ (L : AddSubgroup G) (y : Fractions n),
            out = withResult (.pair (subgroupInput g L) (.fractions y)) ∧
            IsCoatom L ∧ Toll.Lengths T.D T.H T.price.val T.a (Ξ₂ m κ) L y.val) := by
  sorry

end GroupConstrainedIP

end GroupOptimization
