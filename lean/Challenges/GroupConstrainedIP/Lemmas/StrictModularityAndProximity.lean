import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinearData
import Challenges.GroupConstrainedIP.InequalityData
import Challenges.GroupConstrainedIP.LinearStatus
import Challenges.GroupConstrainedIP.MatrixPromises

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Lemma 11.1. The coordinate labels of H give a surjection ψ with kernel B ker Π,
so H represents the quotient ℤⁿ / B ker Π. The target tests both integrality of
B⁻¹z and its label. Here Π and ψ are evaluation with the labels of L and H. -/
def QuotientLabelling {n : ℕ} (L : Labelling.{0} n) (B : Mat ℤ n n) (H : Labelling.{0} n) :=
  H.m = B.det.natAbs * Set.ncard (Set.range (evaluate L.γ)) ∧
  Function.Surjective (evaluate H.γ) ∧
  (∀ z, evaluate H.γ z = 0 ↔ ∃ x, B *ᵥ x = z ∧ evaluate L.γ x = 0) ∧
  (∀ z, evaluate H.γ z = H.r ↔ ∃ x, B *ᵥ x = z ∧ evaluate L.γ x = L.r)

/-- Lemma 11.1. Reject an unattainable target or return the numbered quotient group,
including its addition table, the coordinate labels of ψ and the target. -/
def QuotientReply {n : ℕ} (L : Labelling.{0} n) (B : Mat ℤ n n) (out : Value) :=
  (out = noResult ∧ ¬ ∃ x, evaluate L.γ x = L.r) ∨
  ∃ H : Labelling.{0} n, out = withResult H.input ∧ QuotientLabelling L B H

/-- Lemma 11.1 (Integrality and label in one group).
For every nonsingular B the first conjunct asserts that the target is unattainable
or the mathematical quotient of order |det B| · |im Π| exists with its map and target.
It makes no assertion about the cost of enumerating a table.

For each fixed determinant bound D, a program reads just B and the numbered group
with labels and target. For |det B| ≤ D it constructs the table in strongly polynomial
time for fixed G. A further uniform program reads D as an index and counts it in
the size. Both programs use degrees computable from the group order. Neither
guarantees an answer if |det B| > D. -/
theorem integralityAndLabel :
    (∀ (n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n), B.det ≠ 0 →
      (¬ ∃ x, evaluate L.γ x = L.r) ∨ ∃ H, QuotientLabelling L B H) ∧
    (∀ D : ℕ, ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n),
        (L.G ≃+ G) → B.det ≠ 0 → B.det.natAbs ≤ D →
        let input := Value.pair L.input (.integerMatrix B)
        Runs q (d L.m) (e L.m) (n + L.m) input (QuotientReply L B) C) ∧
    (∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (D n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n),
        (L.G ≃+ G) → B.det ≠ 0 → B.det.natAbs ≤ D →
        let input := Value.pair (.pair L.input (.integerMatrix B)) (.idx D)
        Runs q (d L.m) (e L.m) (n + L.m + D) input (QuotientReply L B) C) := by
  sorry

/-- Lemma 11.2. A working vertex minimizes c over the relaxation. When there is a
labelled integer point, some labelled minimizer satisfies (11.1) at this vertex. -/
def WorkingVertex (I : StrictIP.Data) (Δ : ℕ) (c : Vec ℚ I.n) (v : Fractions I.n) :=
  Vertex I.A (intVec ℚ I.b) v.val ∧
  (∀ y, Circuits.realMat I.A *ᵥ y ≤ intVec ℝ I.b →
    ratVec ℝ c ⬝ᵥ ratVec ℝ v.val ≤ ratVec ℝ c ⬝ᵥ y) ∧
  ((∃ x, I.problem.Feasible x) → ∃ x, I.problem.Feasible x ∧
    (∀ y, I.problem.Feasible y → evaluate c x ≤ evaluate c y) ∧
    ∀ i, |(overQ I.A *ᵥ (intVec ℚ x - v.val)) i| ≤ (((I.n + I.L.m - 1) * Δ : ℕ) : ℚ))

/-- Lemma 11.2 (Proximity in the column space). Preprocessing returns the LP status, a ray if
needed and a working vertex x* when feasible. If the integer problem is feasible, some
labelled working optimum x satisfies ‖Ax − Ax*‖∞ ≤ (n + |G| − 1)Δ as in (11.1). -/
theorem proximityInColumnSpace :
    ∀ Δ : ℕ, 1 ≤ Δ → ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : StrictIP.Data, (I.L.G ≃+ G) → (overQ I.A).rank = I.n →
        RankMinors I.A Δ → Runs q d e I.size I.input fun out ↦
          let F := fun y ↦ Circuits.realMat I.A *ᵥ y ≤ intVec ℝ I.b
          ∃ a : LinearReply I.n, a.Correct F I.c.val I.L.γ ∧
            -- The first field always contains the LP status and its certificate.
            ((out = .pair a.encode (.bit false) ∧ a = .infeasible) ∨
             ∃ v : Fractions I.n, out = .pair a.encode (.fractions v) ∧
               WorkingVertex I Δ (a.workingCost I.c.val) v) := by
  sorry

end GroupOptimization.GroupConstrainedIP
