module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Chains and tables of options (Section 6)

The penalty type R is ℝ in the transversal problem and ℚ in the minimization problem.
A table uses d slots for chains, with empty lists in any unused slots. A row records
one pattern and all the options at that pattern.
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Tables

variable {V G R : Type*} [DecidableEq V] {d k : ℕ}

/-- Section 6. A chain lists distinct elements. Each member selects an initial segment. -/
def Chain (L : Finset (Finset V)) (C : List V) : Prop :=
  C.Nodup ∧ ∀ X ∈ L, ∃ i, X ∩ C.toFinset = (C.take i).toFinset

/-- Section 6. A row gives the segment lengths, the label of the zero-penalty
default, and the finite list of remaining (label, penalty) options. -/
structure Row (G R : Type*) (d : ℕ) where
  lengths : Fin d → ℕ
  defaultLabel : G
  others : List (G × R)

/-- Section 6. The chains and rows of one table. -/
structure Table (V G R : Type*) (d : ℕ) where
  chains : Fin d → List V
  rows : List (Row G R d)

/-- Section 6. At X the pattern is the tuple of selected segment lengths. -/
def Table.pattern (T : Table V G R d) (X : Finset V) (i : Fin d) : ℕ :=
  (X ∩ (T.chains i).toFinset).card

/-- Section 6. Every occurring pattern has exactly one row with a free default.
Additional well-formed rows at unused patterns have no effect on the family.
Every segment length lies within the chain it indexes. -/
def Table.Valid [Zero R] [LE R] (T : Table V G R d) (L : Finset (Finset V)) : Prop :=
  (∀ i, Chain L (T.chains i)) ∧
  (T.rows.map Row.lengths).Nodup ∧
  (∀ X ∈ L, ∃ row ∈ T.rows, row.lengths = T.pattern X) ∧
  ∀ row ∈ T.rows, (∀ i, row.lengths i ≤ (T.chains i).length) ∧
    ∀ a ∈ row.others, 0 ≤ a.2

/-- Section 6. The default or any other listed option at the pattern of X. -/
def Table.Offers [Zero R] (T : Table V G R d) (X : Finset V) (a : G × R) : Prop :=
  ∃ row ∈ T.rows, row.lengths = T.pattern X ∧ a ∈ (row.defaultLabel, 0) :: row.others

/-- Section 6. One independently chosen option per table. -/
abbrev Choices (G R : Type*) (k : ℕ) := Fin k → G × R

/-- Section 6. Total label λ₀ + λ(X) + ∑ aⱼ, including the offset and all element labels. -/
def total [AddCommGroup G] (labels : V → G) (offset : G) (X : Finset V)
    (w : Choices G R k) : G :=
  offset + (∑ v ∈ X, labels v) + ∑ j, (w j).1

/-- Section 6. Sum of the penalties of all chosen options. -/
def penalties [AddCommMonoid R] (w : Choices G R k) : R := ∑ j, (w j).2

/-- Section 6. Slack Δ_F available to a single table under uncrossing. -/
def slack [Add R] [Sub R] (F : Finset V → R) (X Y : Finset V) : R :=
  F (X ∩ Y) + F (X ∪ Y) - F X - F Y

/-- Equation (6.1). At each table the options at X,Y can be replaced at meet and
join, conserving their label sum and increasing their penalties by at most Δ_F. -/
def Uncross [AddCommGroup G] [AddCommGroup R] [LE R]
    (L : Finset (Finset V)) (T : Fin k → Table V G R d) (F : Finset V → R) : Prop :=
  ∀ j, ∀ X ∈ L, ∀ Y ∈ L, ∀ x y, (T j).Offers X x → (T j).Offers Y y →
    ∃ meet join, (T j).Offers (X ∩ Y) meet ∧ (T j).Offers (X ∪ Y) join ∧
      let (a, p) := x
      let (a', p') := y
      let (aMeet, pMeet) := meet
      let (aJoin, pJoin) := join
      aMeet + aJoin = a + a' ∧ pMeet + pJoin ≤ p + p' + slack F X Y

/-- Equation (6.2). The parameter ν uses h(m) = 12(m − 1) from Theorem 1.2. -/
def nu (m d : ℕ) : ℕ := (d + 1) * m + 12 * (m - 1) + 2 * d * m

/-- Equation (6.2). β(G,d,Z) with m = |G| and z = |Z|. -/
def beta (m d z : ℕ) : ℕ := (m - z) * (d + 2 * nu m d)

/-- Theorem 6.2. The depth h(m,d) is β(G,d,{0}). -/
def depth (m d : ℕ) : ℕ := beta m d 1

variable [AddCommGroup G]

/-- Theorem 6.1. The offset plus the sum of the default labels at the all-zero pattern
equals zero. This is the default label of ∅. -/
def DefaultZero (offset : G) (T : Fin k → Table V G ℝ d) : Prop :=
  ∃ a : Fin k → G, (∀ j, ∃ row ∈ (T j).rows, row.lengths = 0 ∧ row.defaultLabel = a j) ∧
    offset + ∑ j, a j = 0

/-- Theorem 6.1. Whenever F exceeds the sum of penalties, the total label lies outside Z. -/
def Avoids (L : Finset (Finset V)) (labels : V → G) (offset : G)
    (T : Fin k → Table V G ℝ d) (F : Finset V → ℝ) (Z : Finset G) : Prop :=
  ∀ X ∈ L, ∀ w : Choices G ℝ k, (∀ j, (T j).Offers X (w j)) →
    0 < F X - penalties w → total labels offset X w ∉ Z

/-- Equation (6.3). The set belongs to L and the options at it attain the target r. -/
def Feasible (L : Finset (Finset V)) (labels : V → G) (offset r : G)
    (T : Fin k → Table V G ℚ d) (X : Finset V) (w : Choices G ℚ k) : Prop :=
  X ∈ L ∧ (∀ j, (T j).Offers X (w j)) ∧ total labels offset X w = r

/-- Equation (6.3). Compare the set and its options with every feasible joint choice. -/
def Minimum (L : Finset (Finset V)) (labels : V → G) (offset r : G)
    (T : Fin k → Table V G ℚ d) (f : Finset V → ℚ) (S : Finset V) (w : Choices G ℚ k) : Prop :=
  Feasible L labels offset r T S w ∧
    ∀ X u, Feasible L labels offset r T X u → f S + penalties w ≤ f X + penalties u

end GroupOptimization.CongruencySubmodular.Tables
