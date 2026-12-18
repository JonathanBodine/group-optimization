import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TrialData
import Challenges.GroupConstrainedIP.Lemmas.RowData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

/-- Claim 15.A. Relaxation of (15.1) with the adjoined coordinate displayed separately. -/
def ColumnRelaxed (F : Mat ℤ p n) (a b : Vec ℤ p) (l u : Option ℤ)
    (x : Vec ℚ n) (t : ℚ) :=
  overQ F *ᵥ x + t • intVec ℚ a ≤ intVec ℚ b ∧
  (∀ h, l = some h → (h : ℚ) ≤ t) ∧ (∀ h, u = some h → t ≤ (h : ℚ))

/-- Claim 15.A. The same data as Column.input in Theorem 15.1. The original
L, F, b, c are packed by rowInput as L, F, no lower bounds, upper bounds b, c.
The remaining fields D, a, ct, g, l, u are Column.D, Fₜ, cₜ, γₜ, ℓₜ, uₜ in that order.
Column.input puts D last and γₜ before cₜ. -/
def localizationInput (L : Labelling.{0} n) (F : Mat ℤ p n) (a b : Vec ℤ p) (D : ℕ)
    (c : Fractions n) (ct : Fractions 1) (g : L.G) (l u : Option ℤ) : Value :=
  .pair (rowInput L c F (fun _ ↦ none) (some ∘ b))
    (.pair (.idx D) (.pair (.integerVector a) (.pair (.fractions ct)
      (.pair (.groupIndex L.e g) (.pair (.endpoint l) (.endpoint u))))))

/-- Claim 15.A. A false first bit reports an empty relaxation. On success the payload
contains the working-objective flag and an LP optimum (v,s). A false flag keeps
the original cost and has a dummy false payload. A true flag switches to zero and
carries the integral improving direction (y,r) of label zero in the last field.
Proximity concerns only the last coordinate s. -/
def LocalizationWithDirection (L : Labelling.{0} n) (g : L.G) (P : Vec ℚ n → ℚ → Prop)
    (cost : Vec ℚ n → ℚ → ℚ) (radius : ℕ) (out : Value) :=
  let feasible := fun (x : Vec ℤ n) (t : ℤ) ↦
    P (intVec ℚ x) t ∧ evaluate L.γ x + t • g = L.r
  (out = noResult ∧ ¬∃ x t, P x t) ∨
  ∃ (v : Fractions n) (s : Fractions 1) (zero : Bool) (saved : Value),
    out = withResult (.pair (.bit zero) (.pair (.pair (.fractions v) (.fractions s)) saved)) ∧
    P v.val (s.val 0) ∧
    (if zero then ∃ (y : Vec ℤ n) (r : ℤ),
        saved = .pair (.integerVector y) (.rat r) ∧ evaluate L.γ y + r • g = 0 ∧
        cost (intVec ℚ y) r < 0 ∧ ∀ x t, P x t → P (x + intVec ℚ y) (t+r)
      else saved = .bit false) ∧
    let w := fun x t ↦ if zero then 0 else cost x t
    (∀ x t, P x t → w v.val (s.val 0) ≤ w x t) ∧
    ((∃ x t, feasible x t) → ∃ x t, feasible x t ∧ |(t : ℚ) - s.val 0| ≤ radius ∧
      ∀ y r, feasible y r → w (intVec ℚ x) t ≤ w (intVec ℚ y) r)

/-- Claim 15.A (Locating the last coordinate). In the proof of Theorem 15.1 use the
original objective until an improving direction is saved in the reply, then use zero. Report an empty
relaxation or find an LP optimum with last coordinate t*. If (15.1) is feasible, some
integer optimum for the working objective satisfies |t − t*| ≤ (s + m)D. -/
theorem locatingLastCoordinate :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n D : ℕ) (L : Labelling.{0} n) (F : Mat ℤ p n)
      (a b : Vec ℤ p) (c : Fractions n) (ct : Fractions 1) (g : L.G) (l u : Option ℤ),
      1 ≤ D → RankMinors F D →
      let cost := fun x t ↦ c.val ⬝ᵥ x + ct.val 0 * t
      let radius := ((overQ F).rank + L.m) * D
      Runs q d e (p+n+L.m+D) (localizationInput L F a b D c ct g l u)
        (LocalizationWithDirection L g (ColumnRelaxed F a b l u) cost radius) := by
  sorry

/-- Claim 15.B. Record a deleted-coordinate assignment, its row contribution and label. -/
structure Contribution (G : Type) (p j : ℕ) where
  witness : Vec ℤ j
  rows : Vec ℤ p
  label : G

/-- Claim 15.B. List the witness first, followed by the two components of its value. -/
def Contribution.output {j : ℕ} (L : Labelling.{0} j) (x : Contribution L.G p j) : Value :=
  .pair (.integerVector x.witness) (.pair (.integerVector x.rows) (.groupIndex L.e x.label))

/-- Claim 15.B. Each attainable pair of row contribution and label occurs exactly
once, with a cheapest witness in the box. -/
def ContributionList {j : ℕ} (L : Labelling.{0} j) (A : Mat ℤ p j) (c : Vec ℚ j)
    (l u : Vec ℤ j) (out : Value) :=
  ∃ xs : List (Contribution L.G p j),
    out = .ofList (Contribution.output L) xs ∧
    (xs.map fun x ↦ (x.rows, x.label)).Nodup ∧
    (∀ x ∈ xs, l ≤ x.witness ∧ x.witness ≤ u ∧
      x.rows = A *ᵥ x.witness ∧ x.label = evaluate L.γ x.witness) ∧
    ∀ y, l ≤ y → y ≤ u → ∃ x ∈ xs, x.rows = A *ᵥ y ∧ x.label = evaluate L.γ y ∧
      evaluate c x.witness ≤ evaluate c y

/-- Claim 15.B (Deleted columns). In the bounded case of Proposition 15.2 fix the rank
bound h and entry bound Φ ≥ ω. Given the j deleted columns with their labels, costs
and intervals, list all attainable contributions, each with a cheapest witness.
The program reads the original column count n and a width bound W as indices.
For fixed G its cost is polynomial in the original dimensions and W. -/
theorem deletedColumnValues (h ω : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) :
    0 < h → 1 ≤ ω → (∀ p n, (ω : ℤ) ≤ columnBound Φ p n) →
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e : ℕ,
      ∀ (p n j W : ℕ) (L : Labelling.{0} j) (A : Mat ℤ p j) (c : Fractions j)
        (l u : Vec ℤ j), j ≤ n → (L.G ≃+ G) → (overQ A).rank ≤ h →
        (∀ i a, |A i a| ≤ columnBound Φ p n) → (∀ i, u i - l i ≤ (W : ℤ)) →
        let block := boxInput L c A (some ∘ l) (some ∘ u) (fun _ ↦ none) (fun _ ↦ none)
        let input := Value.pair (.pair (.idx n) (.idx W)) block
        Runs q d e (p + n + L.m + W) input (ContributionList L A c.val l u) := by
  sorry

open IP.Near Circuits

namespace Deleted

variable (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p))

/-- Proposition 15.2 and Claim 15.C. The deleted rows restricted to Jᶜ have rank
at most k. Restoring any one of them gives the minor bound ω. Thus K bounds the
minors on Jᶜ and serves as the height bound in step (d). -/
def K (k ω : ℕ) := k.factorial * ω ^ k

/-- Proposition 15.2 and Claim 15.C. The deleted columns have rank at most h.
With all entries bounded by Φ, expanding along those columns gives the minor
bound D′ used to restrict the intervals on (x, Ax) in Corollary E.4. -/
def D' (p h k ω Φ : ℕ) := K k ω * (1 + p * Φ) ^ h

/-- Proof of Proposition 15.2, step (b). After finite-interval preprocessing, keep the
working cost as supplied fractions, the original labelling and the intervals on x and Ax. -/
structure Box (p n : ℕ) where
  L : Labelling.{0} n
  c : Fractions n
  l : Vec ℤ n
  u : Vec ℤ n
  a : Vec ℤ p
  b : Vec ℤ p

/-- Proposition 15.2, steps (b) and (d). Claim 15.B and Lemma G.1 use the same width
index from Corollary E.4, computed before restriction to a subset of columns. -/
def Box.widthIndex (B : Box p n) (D' : ℕ) := 2 * (n+p) * B.L.m * D'

/-- Proof of Proposition 15.2, step (b). A stored assignment from Claim 15.B attains its
value on the deleted coordinates and is cheapest among assignments with the same value. -/
def Listed (B : Box p n) (z : J → ℤ) :=
  let allowed := fun x : J → ℤ ↦ ∀ i : J, B.l i ≤ x i ∧ x i ≤ B.u i
  let value := fun x : J → ℤ ↦ ((A.submatrix id (Subtype.val : J → Fin n)) *ᵥ x,
    ∑ i, x i • B.L.γ i)
  let cost := fun x : J → ℤ ↦ ∑ i, x i • B.c.val i
  allowed z ∧ ∀ x, allowed x → value x = value z → cost z ≤ cost x

/-- Proof of Proposition 15.2, step (b). Subtract exactly the row and label contributions
of z. The remaining variables are indexed by Jᶜ, without dummy zero coordinates. -/
def Shifted (B : Box p n) (z : J → ℤ) (x : ↥(Jᶜ) → ℤ) :=
  let shift := A.submatrix id (Subtype.val : J → Fin n) *ᵥ z
  let rows := A.submatrix id (Subtype.val : ↥(Jᶜ) → Fin n) *ᵥ x
  (∀ i : ↥(Jᶜ), B.l i ≤ x i ∧ x i ≤ B.u i) ∧ B.a - shift ≤ rows ∧ rows ≤ B.b - shift ∧
    (∑ i, x i • B.L.γ i) = B.L.r - ∑ i, z i • B.L.γ i

/-- Proof of Proposition 15.2, step (c). The identity coordinates S come first in M. -/
def M := (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ).fromRows (A.submatrix id Subtype.val)

/-- Proof of Proposition 15.2, step (c). The lower block of T₀ has zeros on R. -/
def lowerBlock : Matrix (Fin p) ↥(Jᶜ) ℤ :=
  Matrix.of fun i j ↦ if i ∈ R then 0 else A i j

/-- Proof of Proposition 15.2, step (c). Stack the identity on the lower block. -/
def T₀ := (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ).fromRows (lowerBlock A J R)

variable {r : ℕ} (basis : Fin r → R)

/-- Proof of Proposition 15.2, step (c). E′ selects the ordered basis among rows of R. -/
def E' : Matrix (Fin r) ↥(Jᶜ) ℤ := Matrix.of fun i j ↦ A (basis i) j

/-- Proof of Proposition 15.2, step (c). E′ is a row basis of M − T₀. -/
def ErrorBasis :=
  let rows := (overQ (E' A J R basis)).row
  LinearIndependent ℚ rows ∧ ∀ i, (overQ (M A J - T₀ A J R)).row i ∈
    Submodule.span ℚ (Set.range rows)

/-- Claim 15.C. Apply the circuit-direction test of Corollary 10.4 to the
columns of T₀ indexed by the retained set Jᶜ. -/
def BlockDirection (v : ↥(Jᶜ) → ℤ) :=
  -- Number the retained columns and the coordinates of v by the same bijection.
  let col := (Fintype.equivFin ↥(Jᶜ)).symm
  IndexedCircuitDirection ((T₀ A J R).submatrix id col) (v ∘ col)

/-- Proof of Proposition 15.2, step (d). The auxiliary vector y has one coordinate for
each row of M. Projection to S, the identity block, recovers x on Jᶜ. -/
abbrev Y := (↥(Jᶜ) ⊕ Fin p) → ℤ

/-- Proof of Proposition 15.2, step (d). Decode the identity coordinates y_S. -/
def decode (y : Y (p := p) J) : ↥(Jᶜ) → ℤ := y ∘ Sum.inl

/-- Proof of Proposition 15.2, step (d). H₀ is [−(T₀)_{outside S} I]. -/
def initial := (-(lowerBlock A J R)).fromCols (1 : Mat ℤ p p)

/-- Proof of Proposition 15.2, step (d). Enumerate all integral tuples with each coordinate
between that row's minimum and maximum on the box. The two extrema may have different
witnesses, and different rows need not share a witness. -/
def Enumerated (B : Box p n) (τ : Vec ℤ r) :=
  let allowed := fun x : ↥(Jᶜ) → ℤ ↦ ∀ i : ↥(Jᶜ), B.l i ≤ x i ∧ x i ≤ B.u i
  let value := fun x ↦ E' A J R basis *ᵥ x
  ∀ i, (∃ x, allowed x ∧ value x i ≤ τ i) ∧ ∃ x, allowed x ∧ τ i ≤ value x i

/-- Proof of Proposition 15.2, step (d). Compute (M − T₀)x from E′x = τ over ℚ.
An integral vector e exists exactly when the implied error passes the integrality test. -/
def ImpliedError (τ : Vec ℤ r) (e : Y (p := p) J) :=
  ∃ x, overQ (E' A J R basis) *ᵥ x = intVec ℚ τ ∧
    overQ (M A J - T₀ A J R) *ᵥ x = fun i ↦ (e i : ℚ)

/-- Proof of Proposition 15.2, step (d). Number y with the retained variables first, in increasing
column order, followed by the p row coordinates. Use this order also in (2.1). -/
def trialOrder : Fin (Jᶜ.card + p) ≃ (↥(Jᶜ) ⊕ Fin p) :=
  -- The inverse sends a retained column to its position in Jᶜ and row i to |Jᶜ| + i.
  let retained := (Jᶜ.orderIsoOfFin rfl).toEquiv
  let rows := Equiv.refl (Fin p)
  finSumFinEquiv.symm.trans (Equiv.sumCongr retained rows)

/-- Proof of Proposition 15.2, step (d). Read both blocks of a returned trial vector
in the same order used for the shifted box and the equations. -/
def readTrial (x : Vec ℤ (Jᶜ.card + p)) : Y (p := p) J :=
  let position := (trialOrder (p := p) J).symm
  let retainedPosition := fun j : ↥(Jᶜ) ↦ position (.inl j)
  let rowPosition := fun i : Fin p ↦ position (.inr i)
  Sum.elim (x ∘ retainedPosition) (x ∘ rowPosition)

/-- Proposition 15.2, step (d). Copy the working cost fractions onto the identity
coordinates S. Each of the p row coordinates has cost 0/1. -/
def extendedCost (B : Box p n) : Fractions (Jᶜ.card + p) :=
  let order := trialOrder (p := p) J
  let num := Sum.elim (fun i : ↥(Jᶜ) ↦ B.c.num i) (fun _ : Fin p ↦ (0 : ℤ))
  let den : (↥(Jᶜ) ⊕ Fin p) → {d : ℕ // 0 < d} :=
    Sum.elim (fun i ↦ ⟨B.c.den i, B.c.pos i⟩) (fun _ ↦ ⟨1, Nat.one_pos⟩)
  ⟨num ∘ order, fun i ↦ (den (order i)).val, fun i ↦ (den (order i)).property⟩

/-- Proposition 15.2, steps (b) and (d). Extend the retained labels by zero on
the row coordinates and subtract the label of the deleted assignment z. -/
def extendedLabelling (B : Box p n) (z : J → ℤ) : Labelling.{0} (Jᶜ.card + p) :=
  let γ := Sum.elim (fun i : ↥(Jᶜ) ↦ B.L.γ i) (fun _ : Fin p ↦ (0 : B.L.G))
  let target := B.L.r - ∑ i, z i • B.L.γ i
  ⟨B.L.m, B.L.G, B.L.add, B.L.e, γ ∘ trialOrder J, target⟩

/-- Proposition 15.2, steps (b) and (d). Subtract the deleted contribution from
the row intervals only, then subtract the implied error e from both blocks. -/
def shiftedBox (B : Box p n) (z : J → ℤ) (e : Y (p := p) J) :=
  let shift := A.submatrix id (Subtype.val : J → Fin n) *ᵥ z
  let lo := Sum.elim (fun i : ↥(Jᶜ) ↦ B.l i) (B.a - shift) - e
  let hi := Sum.elim (fun i : ↥(Jᶜ) ↦ B.u i) (B.b - shift) - e
  (lo ∘ trialOrder J, hi ∘ trialOrder J)

/-- Proposition 15.2, step (d). Supply H₀y = 0 in the shifted box with the
working cost and labels on y_S. All arrays follow the same trial order. -/
def shiftedInstance (B : Box p n) (z : J → ℤ) (e : Y (p := p) J) : Center.Data :=
  let (lo, hi) := shiftedBox A J B z e
  let H₀ := (initial A J R).submatrix id (trialOrder J)
  ⟨p, Jᶜ.card + p, extendedLabelling J B z, ⟨H₀, 0, some ∘ lo, some ∘ hi⟩, extendedCost J B⟩

/-- Proof of Proposition 15.2, step (d). The ordered equations E′y_S = τ have zero coefficients
outside S. Each integral target is supplied with denominator one. -/
def trialRows (τ : Vec ℤ r) (i : Fin r) : OrderedRow (Jᶜ.card + p) :=
  ⟨Sum.elim ((E' A J R basis) i) (fun _ : Fin p ↦ 0) ∘ trialOrder J, τ i, 1, Nat.one_pos⟩

/-- Proof of Proposition 15.2, step (d). Skip exactly the tuples with nonintegral implied error.
For every other enumerated tuple charge a guarded run of Lemma G.1 on the shifted
instance, with D = K and the original width index. The answer uses the same order as y. -/
def ExecutedTrials (q : Trial.Program) (d b K D' : ℕ) (B : Box p n) (z : J → ℤ)
    (trial : Vec ℤ r → Option (Y (p := p) J)) :=
  let width := B.widthIndex D'
  ∀ τ, Enumerated A J R basis B τ →
    let error := ImpliedError A J R basis τ
    ((¬∃ e, error e) → trial τ = none) ∧
    ∀ e, error e →
      ∃ answer, Trial.Run q d b (shiftedInstance A J R B z e) (trialRows A J R basis τ)
        K width answer ∧ trial τ = answer.map (readTrial J)

/-- Proof of Proposition 15.2, step (d). Only the identity coordinates carry costs. -/
def cost (B : Box p n) (x : ↥(Jᶜ) → ℤ) := ∑ i, x i • B.c.val i

/-- Claim 15.C. Answers are the decoded points returned for enumerated tuples. -/
def Returned (B : Box p n) (trial : Vec ℤ r → Option (Y (p := p) J)) (x : ↥(Jᶜ) → ℤ) :=
  ∃ τ y, Enumerated A J R basis B τ ∧ trial τ = some y ∧ decode J y = x

/-- Claim 15.C. A correct pair yields a cheapest point if the shift is feasible.
Every enumerated trial fails if it is infeasible. -/
def OptimalAnswer (B : Box p n) (z : J → ℤ) (trial : Vec ℤ r → Option (Y (p := p) J)) :=
  let F := Shifted A J B z
  ((∃ x, F x) → ∃ y, Returned A J R basis B trial y ∧ ∀ x, F x → cost J B y ≤ cost J B x) ∧
  ((¬∃ x, F x) → ∀ τ, Enumerated A J R basis B τ → trial τ = none)

/-- Claim 15.C. On every retained pair each returned point is feasible for the shift. -/
def SafeAnswers (B : Box p n) (z : J → ℤ) (trial : Vec ℤ r → Option (Y (p := p) J)) :=
  ∀ x, Returned A J R basis B trial x → Shifted A J B z x

/-- Proof of Proposition 15.2, step (d). The finite intervals on x and Ax have the same width
bound before and after subtracting the contributions and implied error. -/
def Box.WidthBound (B : Box p n) (D' : ℕ) :=
  let width : ℤ := B.widthIndex D'
  (∀ j, B.u j - B.l j ≤ width) ∧ ∀ i, B.b i - B.a i ≤ width

end Deleted

open Deleted

/-- Claim 15.C. The bound on the error rows for a correct pair holds for every
choice of basis and every circuit direction of the block matrix. -/
def ErrorRowBound (A : Mat ℤ p n) (ω : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  ∀ r (basis : Fin r → R), ErrorBasis A J R basis →
    ∀ v, BlockDirection A J R v → ∀ i, ((E' A J R basis *ᵥ v) i).natAbs ≤ ω

/-- Proof of Proposition 15.2, step (d). Run the guarded trials for each listed shift
and error basis. Claim 15.C guarantees safety on every retained pair and optimization
or failure for the whole family on a correct pair. -/
def StepDTrials (q : Trial.Program) (G : Type) [AddCommGroup G] (d b : ℕ)
    (A : Mat ℤ p n) (h k ω : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p)) (K D' : ℕ) :=
  ∀ r (basis : Fin r → R), ErrorBasis A J R basis →
    ∀ (B : Box p n) z, (B.L.G ≃+ G) → B.WidthBound D' → Listed A J B z →
      ∃ trial, ExecutedTrials A J R basis q d b K D' B z trial ∧
        SafeAnswers A J R basis B z trial ∧
        (CorrectPair A h k ω J R → OptimalAnswer A J R basis B z trial)

/-- Claim 15.C (Correct pairs). In Proposition 15.2 assume the entry bound Φ, rank
bounds h on the deleted columns and k on the restricted deleted rows, and minor
bound ω for each restored row. Step (a) keeps a correct pair. For every correct pair
and error basis, |e′v| ≤ ω on circuit directions. On a kept pair, run the guarded trials
of Lemma G.1 in polynomial time in the dimensions and width index, with polynomial
register sizes. On a correct pair they optimize every feasible shift and all fail
on an infeasible shift. On any kept pair each returned point is feasible. -/
theorem correctPairs :
    ∀ k ω : ℕ, 0 < k → 0 < ω →
    ∃ q : Trial.Program, ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d b : ℕ,
    ∀ (p n : ℕ) (A : Mat ℤ p n) (h Φ : ℕ), 0 < h → ω ≤ Φ →
      (∀ i j, (A i j).natAbs ≤ Φ) → (∃ J R, CorrectPair A h k ω J R) →
      -- (a) At least one pair kept by the TU test is correct.
      (∃ J R, RetainedPair A h k J R ∧ CorrectPair A h k ω J R) ∧
      -- (c) For every correct pair, each row of E′ satisfies |e′v| ≤ ω on circuits of T₀.
      (∀ J R, CorrectPair A h k ω J R → ErrorRowBound A ω J R) ∧
      -- (d) For every kept pair, trials return only feasible points. On a correct pair
      -- the cheapest point solves each feasible shift and all trials fail otherwise.
      (∀ J R, RetainedPair A h k J R →
        StepDTrials q G d b A h k ω J R (K k ω) (D' p h k ω Φ)) := by
  sorry

/-- Lemma 15.3 (Minors after adjoining a row). For nonzero integral u and integral v,
every minor of T + auvᵀ is affine in a, of the form σ + aξ. For |s| ≤ 1 and positive
bounds ω, ω′, the inequalities |σ| ≤ ω and |sσ − ξ| ≤ ω′ for every minor bound all
square minors of T with vᵀ adjoined by 2ωω′ in magnitude. -/
theorem minorsAfterAdjoiningRow :
    ∀ (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) (s : ℤ) (ω ω' : ℕ), u ≠ 0 →
      |s| ≤ 1 → 1 ≤ ω → 1 ≤ ω' →
      let minor := fun (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n) (a : ℤ) ↦
        ((T + a • vecMulVec u v).submatrix I J).det
      (∀ k I J, ∃ σ ξ, ∀ a, minor k I J a = σ + a*ξ) ∧
      ((∀ k I J, ∃ σ ξ, (∀ a, minor k I J a = σ + a*ξ) ∧
        σ.natAbs ≤ ω ∧ (s*σ-ξ).natAbs ≤ ω') →
        AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) (2*ω*ω')) := by
  sorry

end GroupOptimization.GroupConstrainedIP
