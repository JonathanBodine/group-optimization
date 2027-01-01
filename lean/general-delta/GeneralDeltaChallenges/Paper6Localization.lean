import GeneralDeltaChallenges.Paper1

/-! # Theorem 6.1(1), localization of a direct sum of labelled boxes

For the explicit direct sum, each component is stored in the ambient
coordinates, with zero rows of the displayed column basis outside its
own coordinate set, and offset and endpoints zero
there. The solution is the sum of the padded vectors. The coordinates need
not be contiguous. In fact the theorem below allows overlapping coordinate
sets with the indicated sum semantics, so a disjointness test is unnecessary.
The one-component specialization accepts exactly the input of Problem 1.4. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP

/-- One of the supplied affine pieces, before costs and labels. -/
structure Piece (N : ℕ) where
  r : ℕ
  A : Mat ℤ N r
  a : Fractions N
  lower : Vec (Option ℤ) N
  upper : Vec (Option ℤ) N

def Piece.input {N : ℕ} (P : Piece N) : Value :=
  .pair (.integerMatrix P.A) (.pair (.fractions P.a) (.pair (.ends P.lower) (.ends P.upper)))

structure SumBox where
  N : ℕ
  b : ℕ
  L : Labelling.{0} N
  c : Vec ℤ N
  P : Fin b → Piece N

namespace SumBox

variable (I : SumBox)

def input : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair I.L.input (.pair (.integerVector I.c)
    (.vec I.b fun i ↦ (I.P i).input)))

def part (i : Fin I.b) (r : I.L.G) : S1.Box where
  N := I.N
  r := (I.P i).r
  A := (I.P i).A
  a := (I.P i).a
  lower := (I.P i).lower
  upper := (I.P i).upper
  c := I.c
  L := { I.L with r := r }

def Promised (D g : ℕ) : Prop :=
  I.L.m ≤ g ∧ ∀ i, (I.part i I.L.r).Promised D g

def Feasible (y : Vec ℤ I.N) : Prop :=
  ∃ x : Fin I.b → Vec ℤ I.N, y = ∑ i, x i ∧
    (∀ i, intVec ℚ (x i) - (I.P i).a.val ∈ (I.part i I.L.r).space ∧
      Within (I.P i).lower (I.P i).upper (x i)) ∧
    evaluate I.L.γ y = I.L.r

def Direction (d : Vec ℤ I.N) : Prop :=
  ∃ z : Fin I.b → Vec ℤ I.N, d = ∑ i, z i ∧
    (∀ i, intVec ℚ (z i) ∈ (I.part i I.L.r).space ∧
      Recedes (I.P i).lower (I.P i).upper (z i)) ∧
    evaluate I.L.γ d = 0

def Correct : Answer I.N → Prop
  | .infeasible => ∀ y, ¬ I.Feasible y
  | .optimal y => I.Feasible y ∧ ∀ z, I.Feasible z → I.c ⬝ᵥ z ≤ I.c ⬝ᵥ y
  | .unbounded y d => I.Feasible y ∧ I.Direction d ∧ d ≠ 0 ∧ 0 < I.c ⬝ᵥ d

end SumBox

/-- A singleton local box is encoded by its common lower and upper endpoint.
The space, offset, labels, target and cost are retained from the input.
The finite output includes feasibility, equivalence of optimal values, and
the guarantee that *any* point feasible in the restriction is optimal. -/
def Localized {N : ℕ} (D g : ℕ) (F : Vec ℤ N → Prop) (R : Vec ℤ N → Prop)
    (c : Vec ℤ N) : Answer N → Prop
  | .infeasible => ∀ y, ¬ F y
  | .unbounded y d => F y ∧ R d ∧ d ≠ 0 ∧ 0 < c ⬝ᵥ d
  | .optimal x =>
    (∀ i, x i - x i ≤ (2 * (N + g) * D : ℕ)) ∧
    (∃ y, F y ∧ x ≤ y ∧ y ≤ x) ∧
    ∀ y, F y → x ≤ y → y ≤ x → ∀ z, F z → c ⬝ᵥ z ≤ c ⬝ᵥ y

def Localization : Prop :=
  ∀ D g : ℕ, 1 ≤ D → 1 ≤ g →
    (∃ (q : ICode) (d e : ℕ), ∀ I : S1.Box, I.Promised D g →
      Solves q d e I.N I.input (Localized D g I.Feasible I.Direction I.c)) ∧
    (∃ (q : ICode) (d e : ℕ), ∀ I : SumBox, I.Promised D g →
      Solves q d e (I.N+I.b) I.input (Localized D g I.Feasible I.Direction I.c))

end GroupOptimization.GeneralDeltaIP.Paper.S6
