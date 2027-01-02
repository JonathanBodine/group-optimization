import TrimodularIP.Adaptive.Token
import TrimodularIP.Algorithm.AllTight
import TrimodularIP.SearchCode.Dual
import TrimodularIP.SearchCode.Compose

/-!
# Lemma 3.5. Remaining branch after the first vertex LP
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical



/-- The fractional branch receives an optimal vertex and a supporting
price vector as rational fractions, in addition to the initial data. -/
def FractionalTrials : Prop :=
  ∀ {Ω : Type} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w : ∀ i, Vec ℤ (n i)}
    {t : Ω → ℤ} {T : Ω → ℕ} {x : ∀ i, Fractions (n i)} {c : ∀ i, Fractions (m i)}
    {src : Ω → Value},
    Binary src (fun _ ↦ Seed.seed true) →
    Binary src (fun i ↦ (X i).encoded (w i)) →
    Binary src (fun i ↦ .rat (t i)) →
    Binary src (fun i ↦ token (m i) (T i)) →
    Binary src (fun i ↦ .fractions (x i)) →
    Binary src (fun i ↦ .fractions (c i)) →
    (∀ i, Full (X i).Q) →
    (∀ i f, |((X i).Q.submatrix f id).det| ≤ 3) →
    (∀ i, (X i).Vertex (liftQ (x i).val)) →
    (∀ i, ¬IntegralPoint (liftQ (x i).val)) →
    (∀ i, (X i).OptimalPrices (liftQ (x i).val) (w i)
      (liftQ (c i).val ∘ Subtype.val)) →
    (∀ i, 0 ≤ gap (w i) (t i) (liftQ (x i).val)) →
    Procedure src (fun i out ↦ ∃ b, out = .bit b ∧ (X i).TrialAnswer (w i) (t i) (T i) b)

end GroupOptimization.TrimodularIP.UnitBox
