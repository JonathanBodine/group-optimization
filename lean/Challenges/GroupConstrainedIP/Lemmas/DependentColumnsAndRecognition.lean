import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.RowData
import Challenges.GroupConstrainedIP.MatrixPromises
import Challenges.GroupConstrainedIP.MinorHeight

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Lemma H.1. The factorization reply gives the rank s and both integral factors.
The matrix F is determined by A and P. -/
def factorOutput {n s : ℕ} (P : Mat ℤ n s) (Q : Mat ℤ s n) : Value :=
  .pair (.idx s) (.pair (.integerMatrix P) (.integerMatrix Q))

/-- Lemma H.1. The original row-interval problem followed by the supplied factors. -/
def factorInput {p n s : ℕ} (L : Labelling.{0} n) (c : Fractions n) (A : Mat ℤ p n)
    (l u : Vec (Option ℤ) p) (P : Mat ℤ n s) (Q : Mat ℤ s n) : Value :=
  .pair (rowInput L c A l u) (.pair (.integerMatrix P) (.integerMatrix Q))

/-- Lemma H.1. Save the recovery data alongside the reduced problem over the quotient. -/
def reducedOutput {p s : ℕ} (memory : Value) (H : Labelling.{0} s) (w : Fractions s)
    (F : Mat ℤ p s) (l u : Vec (Option ℤ) p) : Value :=
  .pair memory (rowInput H w F l u)

/-- Lemma H.1. Recovery receives the original data, saved memory and reduced answer. -/
def recoveryInput {s : ℕ} (input memory : Value) (ans : Answer s) : Value :=
  .pair input (.pair memory (.ipAnswer ans))

/-- Lemma H.1. Mod out precisely by the labels of (I − PQ)ℤⁿ. The reduced coordinates
have the labels of the columns of P modulo this subgroup, with the projected target. -/
def QuotientLabels {n s : ℕ} (L : Labelling.{0} n) (H : Labelling.{0} s)
    (P : Mat ℤ n s) (Q : Mat ℤ s n) :=
  ∃ π : L.G →+ H.G, Function.Surjective π ∧
    (∀ g, π g = 0 ↔ ∃ z : Vec ℤ n, evaluate L.γ ((1 - P*Q) *ᵥ z) = g) ∧
    H.r = π L.r ∧ ∀ j, H.γ j = π (evaluate L.γ (P.col j))

/-- Lemma H.1. The reduced feasible set is exactly the image of the original one. -/
def FeasibleImage {p n s : ℕ} (L : Labelling.{0} n) (H : Labelling.{0} s)
    (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n) (l u : Vec (Option ℤ) p) :=
  ∀ y, (Within l u ((A*P) *ᵥ y) ∧ evaluate H.γ y = H.r) ↔
    ∃ x, Within l u (A *ᵥ x) ∧ evaluate L.γ x = L.r ∧ Q *ᵥ x = y

/-- Lemma H.1. If the cost factors through Q, keep cᵀP. Otherwise use zero and
save an improving, label-preserving integral direction in the kernel of Q. -/
def LinealityCost {n s : ℕ} (L : Labelling.{0} n) (c : Fractions n)
    (P : Mat ℤ n s) (Q : Mat ℤ s n) (w : Fractions s) (ray : Option (Vec ℤ n)) :=
  let factors := ∀ z, evaluate c.val ((1 - P*Q) *ᵥ z) = 0
  match ray with
  | none => factors ∧ ∀ j, w.val j = evaluate c.val (P.col j)
  | some r => ¬factors ∧ w.val = 0 ∧ Q *ᵥ r = 0 ∧ evaluate L.γ r = 0 ∧ evaluate c.val r < 0

/-- Lemma H.1. Recovery lifts the supplied point and, when the cost factors, the
supplied direction. With zero working cost it returns the saved kernel direction. -/
def LiftsThrough {n s : ℕ} (Q : Mat ℤ s n) (ray : Option (Vec ℤ n)) :
    Answer s → Answer n → Prop
  | .infeasible, .infeasible => True
  | .optimal y, .optimal x => ray = none ∧ Q *ᵥ x = y
  | .optimal y, .unbounded x r => ray = some r ∧ Q *ᵥ x = y
  | .unbounded y v, .unbounded x r => ray = none ∧ Q *ᵥ x = y ∧ Q *ᵥ r = v
  | _, _ => False

/-- Lemma H.1. Output both the reduced problem and recovery data. A false flag
means the cost factors. The other flag accompanies the actual kernel direction. -/
def LinealityReduction {p n s : ℕ} (L : Labelling.{0} n) (c : Fractions n)
    (A : Mat ℤ p n) (l u : Vec (Option ℤ) p) (P : Mat ℤ n s) (Q : Mat ℤ s n)
    (post : ICode) (d e : ℕ) (out : Value) :=
  ∃ (H : Labelling.{0} s) (w : Fractions s) (ray : Option (Vec ℤ n)) (saved : Value),
    QuotientLabels L H P Q ∧ FeasibleImage L H A P Q l u ∧ LinealityCost L c P Q w ray ∧
    let memory := Value.pair saved (match ray with
      | none => .bit false
      | some r => .pair (.bit true) (.integerVector r))
    out = reducedOutput memory H w (A*P) l u ∧
    ∀ ans, RowAnswer H w (A*P) l u ans →
      let data := recoveryInput (factorInput L c A l u P Q) memory ans
      Solves post d e data.words data fun result ↦
        RowAnswer L c A l u result ∧ LiftsThrough Q ray ans result

/-- Lemma H.1 (Removing lineality). Construct the integral factors for fixed Δ. Separately,
for arbitrary supplied factors and fixed G, reduce to F using a quotient group and lift every
valid reply. The recovery bound counts the saved memory and the solver reply. -/
theorem removingLineality :
    (∀ Δ : ℕ, 1 ≤ Δ → ∃ (q : ICode) (d e : ℕ), ∀ p n (A : Mat ℤ p n), RankMinors A Δ →
      let s := (overQ A).rank
      Runs q d e (p+n) (.pair (.idx n) (.integerMatrix A)) fun out ↦
        ∃ (P : Mat ℤ n s) (Q : Mat ℤ s n),
          let F := A * P
          out = factorOutput P Q ∧
          Q * P = 1 ∧ A = F * Q ∧ RankMinors F Δ ∧ (overQ F).rank = s ∧
          Circuits.columns F = Circuits.columns A ∧
          ∀ S, LinearIndepOn ℚ (overQ F).row S ↔ LinearIndepOn ℚ (overQ A).row S) ∧
    ∃ pre post : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e : ℕ,
      ∀ (p n s : ℕ) (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n)
        (L : Labelling.{0} n) (c : Fractions n) (l u : Vec (Option ℤ) p),
        (L.G ≃+ G) → (overQ A).rank = s → Q * P = 1 → A * P * Q = A →
        let input := factorInput L c A l u P Q
        Runs pre d e (p+n+s+L.m) input (LinealityReduction L c A l u P Q post d e) := by
  sorry

end GroupOptimization.GroupConstrainedIP
