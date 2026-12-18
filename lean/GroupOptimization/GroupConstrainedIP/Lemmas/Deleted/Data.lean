import Mathlib
import GroupOptimization.Affine.TwoRows
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.PrefixData
import Challenges.GroupConstrainedIP.Lemmas.RowData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

open IP.Near Circuits

namespace Deleted

variable (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p))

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

/-- Proof of Proposition 15.2, step (d). Hᵢ adds the first i equations of E′ on y_S. -/
def H (i : ℕ) (hi : i ≤ r) :=
  let W := (E' A J R basis).submatrix (fun j : Fin i ↦ j.castLE hi) id
  (initial A J R).fromRows (W.fromCols (0 : Mat ℤ i p))

/-- Proof of Proposition 15.2, step (d). Lemma G.1 takes K as its prefix height bound. -/
def TrialBounds (K : ℕ) :=
  ∀ i (hi : i ≤ r), μ (columns (H A J R basis i hi)ᵀ) ≤ K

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

/-- Proof of Proposition 15.2, step (d). The actual problem in y for a single τ.
Subtract e from the bounds on Mx after shifting by z. Put the labels on S and add
the ordered equations E′y_S = τ to the TU equations H₀y = 0. -/
def TrialPoint (B : Box p n) (z : J → ℤ) (τ : Vec ℤ r) (e y : Y (p := p) J) :=
  let shift := A.submatrix id (Subtype.val : J → Fin n) *ᵥ z
  let lo := Sum.elim (fun i : ↥(Jᶜ) ↦ B.l i) (B.a - shift)
  let hi := Sum.elim (fun i : ↥(Jᶜ) ↦ B.u i) (B.b - shift)
  let x := decode J y
  lo - e ≤ y ∧ y ≤ hi - e ∧ initial A J R *ᵥ y = 0 ∧ E' A J R basis *ᵥ x = τ ∧
    (∑ i, x i • B.L.γ i) = B.L.r - ∑ i, z i • B.L.γ i

/-- Proof of Proposition 15.2, step (d). Only the identity coordinates carry costs. -/
def cost (B : Box p n) (x : ↥(Jᶜ) → ℤ) := ∑ i, x i • B.c.val i

/-- Proof of Proposition 15.2, step (d). Skip nonintegral errors. Apply the guarantee
of Lemma G.1 only to the constructed TU trial, with no assumption on decoded answers. -/
def Trials (K : ℕ) (B : Box p n) (z : J → ℤ) (trial : Vec ℤ r → Option (Y (p := p) J)) :=
  ∀ τ, Enumerated A J R basis B τ →
    let error := ImpliedError A J R basis τ
    ((¬∃ e, error e) → trial τ = none) ∧
    ∀ e, error e → TrialGuarantee (TrialBounds A J R basis K)
      (TrialPoint A J R basis B z τ e) (cost J B ∘ decode J) (trial τ)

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

end GroupOptimization.GroupConstrainedIP
