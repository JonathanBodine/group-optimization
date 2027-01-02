module

public import TrimodularChallenges.UnitProgram

/-! # Lemma 3.3 · Nearby bit assignments and construction of a suitable row set -/

@[expose] public section
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits IP Polyhedra GroupConstrainedIP GroupSFM.Machine
open scoped Classical

/-- The distance sum and the dependence are promises. The modulus and
the dependence vector are absent from the program input. -/
structure BitQuery (K : ℕ) where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  u : Vec ℚ n
  J : Finset (Fin m)
  full : LinearIndependent ℝ (realMat X.Q).col
  minors : ∀ f : Fin n → Fin m, |(X.Q.submatrix f id).det| ≤ 3
  reference : X.LPQuery w t (fun j ↦ (u j : ℝ))
  close : ∃ p μ, X.CloseRows (fun j ↦ (u j : ℝ)) K J p μ

namespace BitQuery

variable {K : ℕ} (I : BitQuery K)

def input := Value.pair (I.X.encoded I.w)
  (.pair (.rat I.t) (.pair (.rats I.u) (.mask I.J)))

def result (out : Value) : Prop :=
  (∃ x, out = .pair (.bit true) (.integerVector x) ∧ I.X.Qualifies I.w I.t x) ∨
  (∃ a, out = .pair (.bit false) (.integerVector a) ∧
    I.X.MarginOne (fun j ↦ (I.u j : ℝ)) I.w I.t a)

end BitQuery

/-- Part (b). D is indexed by tight rows. r extends the representative
by arbitrary entries at loose positions. Its restriction to the tight
rows agrees with H on chart coordinates, i.e. on writing a lattice vector
of col(D) as Dy. The identity rows recover the integral y. -/
structure RepresentativeQuery where
  m : ℕ
  n : ℕ
  K : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  u : Fractions n
  v : Vec ℚ n
  p : ℤ
  B : Mat ℤ n n
  D : Matrix (X.Tight (fun j ↦ (v j : ℝ))) (Fin n) ℤ
  z : Vec ℤ n
  H : Vec ℤ n
  r : Vec ℤ m
  minors : ∀ f : Fin n → Fin m, |(X.Q.submatrix f id).det| ≤ 3
  feasible : X.Feasible (fun j ↦ (u.val j : ℝ))
  basis : ∃ b, B = X.basis (fun j ↦ (v j : ℝ)) b
  chart : X.Coordinates (fun j ↦ (v j : ℝ)) B D z p
  test : ChartTest B (fun j ↦ (v j : ℝ)) z p H
  congruence : ∀ y : Vec ℤ n, (r ∘ Subtype.val) ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p]
  budget :
    let x := realMat D *ᵥ (realMat B *ᵥ ((fun j ↦ (u.val j : ℝ)) - (fun j ↦ (v j : ℝ))))
    (∑ i : X.Tight (fun j ↦ (v j : ℝ)), |(r i.val : ℝ)| * x i) ≤ (K : ℝ)

/-- The machine computes D and the position costs from the basis and
the query. It receives neither a bound K nor a precomputed support. -/
def RepresentativeQuery.input (I : RepresentativeQuery) :=
  Value.pair (I.X.encoded I.w) (.pair (.fractions I.u)
    (.pair (.rats I.v) (.pair (.integerMatrix I.B) (.integerVector I.r))))

/-- Part (a) has a dimension-only time bound on all inputs. For short
non-query data, even the width is polynomial in m+n and the length of u.
Part (b) is one uniform program over all budgets. -/
def NearbyBitAssignments : Prop :=
  (∀ K : ℕ, 1 ≤ K →
    (∃ (program : ICode) (d e : ℕ), ∀ I : BitQuery K,
      Runs program d e (I.m + I.n) I.input I.result) ∧
    ∃ (program : ICode) (a : ℕ), ∀ d : ℕ, ∃ b : ℕ, ∀ I : BitQuery K,
      max (I.X.encoded I.w).width (Value.rat I.t).width ≤ (I.m + I.n + 2)^d →
      ∃ cost out, IExec program I.input cost out ∧ cost.calls = 0 ∧
        cost.time ≤ (I.m + I.n + 2)^a ∧
        cost.bits ≤ (I.m + I.n + (∑ j, RationalTape.ratSize (I.u j)) + 2)^b ∧
        I.result out) ∧
  ∃ (program : ICode) (d e : ℕ), ∀ I : RepresentativeQuery,
    Runs program d e (I.input.words + I.input.width) I.input (fun out ↦
      ∃ J, out = .mask J ∧ ∃ μ, I.X.CloseRows (fun j ↦ (I.u.val j : ℝ)) I.K J I.p μ)

end GroupOptimization.TrimodularIP
