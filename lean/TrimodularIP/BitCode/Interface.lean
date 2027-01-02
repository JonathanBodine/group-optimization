import TrimodularIP.SearchCode.Compose
import TrimodularIP.Algorithm.PositionCost
import TrimodularIP.Algorithm.BitSearch
import TrimodularIP.Positive.Padded
import TrimodularChallenges.UnitProgram

/-!
# Inputs and outputs of Lemma 3.3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



variable {m n : ℕ}

def payload (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (s : Query m) :=
  Value.pair (X.encoded w) (.pair (.rat t) (.rats s))

def answer (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (u : Point n) (out : Value) :=
  (∃ z : Vec ℤ n, out = .pair (.bit true) (.integerVector z) ∧ X.Qualifies w t z) ∨
  (∃ a : Vec ℤ m, out = .pair (.bit false) (.integerVector a) ∧ X.MarginOne u w t a)

/-- Part (a). Only J, its modulus, the reference slacks and the original
box data are accessible. The dependence is a promise on the input. -/
def rowsInput (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (s : Query m)
    (J : Finset (Fin m)) (p : ℤ) :=
  Value.pair (Seed.seed true) (.pair (payload X w t s) (.pair (.mask J) (.idx p.natAbs)))

/-- Input to the composition of (b) and (a), with zero rows retained
in the tight chart at the indices of all loose rows. -/
def queryInput (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (s : Query m)
    (D : Mat ℤ m n) (rep : Vec ℤ m) (xp : Query m) (p : ℤ) :=
  Value.pair (Seed.seed true) (.pair (X.encoded w) (.pair (.rat t) (.pair (.rats s)
    (.pair (.integerMatrix D) (.pair (.integerVector rep) (.pair (.rats xp) (.idx p.natAbs)))))))

/-- Lemma 3.3 applied with a fixed budget K. Only the explicit data in
queryInput are available to the same program for an entire family. -/
def FromRepresentative : Prop :=
  ∀ (K : ℕ) {Ω : Type} {m n : Ω → ℕ}
      {X : ∀ i, UnitBox (Fin (m i)) (n i)} {v u : ∀ i, Point (n i)}
      {B : ∀ i, Mat ℤ (n i) (n i)} {D : ∀ i, Matrix ((X i).Tight (v i)) (Fin (n i)) ℤ}
      {p t : Ω → ℤ} {w z H : ∀ i, Vec ℤ (n i)} {r : ∀ i, Vec ℤ (m i)}
      {s x : ∀ i, Query (m i)},
    (∀ i, Full (X i).Q) →
    (∀ i (f : Fin (n i) → Fin (m i)), |((X i).Q.submatrix f id).det| ≤ 3) →
    (∀ i, (X i).Coordinates (v i) (B i) (D i) (z i) (p i)) →
    (∀ i, ChartTest (B i) (v i) (z i) (p i) (H i)) →
    (∀ i, (X i).Feasible (u i)) →
    (∀ i, liftQ (s i) = (X i).slack (u i)) →
    (∀ i j, (x i j.val : ℝ) = (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) j) →
    (∀ i (y : Vec ℤ (n i)), (r i ∘ Subtype.val) ⬝ᵥ (D i *ᵥ y) ≡ H i ⬝ᵥ y [ZMOD p i]) →
    (∀ i, Representatives.cost (realVec (r i ∘ Subtype.val))
      (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) ≤ (K : ℝ)) →
    Procedure (fun i ↦ queryInput (X i) (w i) (t i) (s i) (Positive.Pad.matrix (D i))
      (r i) (x i) (p i)) (fun i ↦ answer (X i) (w i) (t i) (u i))

/-- The budget and the size of the associated search space. -/
def budget (m K : ℕ) := Value.pair (.idx K) (.idx ((m+1)^K))

/-- A single search program for all budgets at once, polynomial in
the size of the padded instance. -/
def DynamicRepresentative : Prop :=
  ∀ {Ω : Type} (K : Ω → ℕ) {m n : Ω → ℕ}
      {X : ∀ i, UnitBox (Fin (m i)) (n i)} {v u : ∀ i, Point (n i)}
      {B : ∀ i, Mat ℤ (n i) (n i)} {D : ∀ i, Matrix ((X i).Tight (v i)) (Fin (n i)) ℤ}
      {p t : Ω → ℤ} {w z H : ∀ i, Vec ℤ (n i)} {r : ∀ i, Vec ℤ (m i)}
      {s x : ∀ i, Query (m i)},
    (∀ i, Full (X i).Q) →
    (∀ i (f : Fin (n i) → Fin (m i)), |((X i).Q.submatrix f id).det| ≤ 3) →
    (∀ i, (X i).Coordinates (v i) (B i) (D i) (z i) (p i)) →
    (∀ i, ChartTest (B i) (v i) (z i) (p i) (H i)) →
    (∀ i, (X i).Feasible (u i)) →
    (∀ i, liftQ (s i) = (X i).slack (u i)) →
    (∀ i j, (x i j.val : ℝ) = (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) j) →
    (∀ i (y : Vec ℤ (n i)), (r i ∘ Subtype.val) ⬝ᵥ (D i *ᵥ y) ≡ H i ⬝ᵥ y [ZMOD p i]) →
    (∀ i, Representatives.cost (realVec (r i ∘ Subtype.val))
      (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) ≤ (K i : ℝ)) →
    Procedure (fun i ↦ .pair (queryInput (X i) (w i) (t i) (s i) (Positive.Pad.matrix (D i))
      (r i) (x i) (p i)) (budget (m i) (K i)))
      (fun i ↦ answer (X i) (w i) (t i) (u i))

end GroupOptimization.TrimodularIP.Nearby
