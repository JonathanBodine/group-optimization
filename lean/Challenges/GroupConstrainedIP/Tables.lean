module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntegerData

/-!
# Section 3.1. Minimum costs for a prescribed trace and label

Theorems 6.1 and 9.1 take the finite entries of C as input and assume
the splitting property of Definition 4.1.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Polyhedra

/-- Conformality in Section 2.2 and Definition 4.1 requires vanishing on the zero
coordinates of z and agreement of signs elsewhere. -/
def ConformalTo {J : Type} (c z : J → ℤ) : Prop :=
  ∀ j, (z j = 0 → c j = 0) ∧ 0 ≤ c j * z j

end Polyhedra

namespace ResiduePatterns

open Polyhedra

/-- Section 3.1. A trace q has three integer coordinates. -/
abbrev Triple := Vec ℤ 3

/-- Section 3.1. W is the lattice of zero-sum traces. -/
def W : Set Triple := {u | u 0 + u 1 + u 2 = 0}

/-- In Definition 4.1 a zero-sum triple with entries between −1 and 1 is zero or a unit transfer.
-/
def UnitTransferOrZero : Set Triple := {u ∈ W | ∀ i, |u i| ≤ 1}

end ResiduePatterns

namespace Ports

open Polyhedra ResiduePatterns Finset

variable {G : Type*}

/-- Section 3.1 stores finite entries (q, h, C(q, h)). Missing pairs have cost +∞. -/
structure Entry (G : Type*) where
  q : Triple
  h : G
  c : ℚ

/-- Section 3.1 lists each finite pair of C once and requires a nonempty domain Ω. -/
structure Table (G : Type*) where
  size : ℕ
  row : Fin size → Entry G
  nonempty : 0 < size
  valid : ∀ i, (row i).q ∈ W
  distinct : Function.Injective fun i ↦ ((row i).q, (row i).h)

namespace Table

variable (T : Table G)

/-- Section 3.1. The entry C(q, h) has finite cost c. -/
def offers (q : Triple) (h : G) (c : ℚ) : Prop :=
  ∃ i, T.row i = ⟨q,h,c⟩

/-- Section 3.1. Ω consists of traces in W with a finite entry in C. -/
def domain : Finset Triple := univ.image fun i ↦ (T.row i).q

end Table

variable [AddCommGroup G]

/-- Definition 4.1 indexes increments by position so identical increments remain distinct. -/
structure Changes (G : Type*) where
  n : ℕ
  step : Fin n → Triple
  label : Fin n → G

/-- Definition 4.1 and (4.1). A single conformal list of increments joins a to b
and obeys the price inequality for every partition, including empty blocks. -/
def Table.SplittingList (C : Table G) (a b : Entry G) (D : Changes G) :=
  (∑ i, D.step i) = b.q - a.q ∧ (∑ i, D.label i) = b.h - a.h ∧
  (∀ i, D.step i ∈ UnitTransferOrZero ∧ ConformalTo (D.step i) (b.q - a.q)) ∧
  ∀ s : ℕ, 0 < s → ∀ z : Fin D.n → Fin s, ∃ p : Fin s → ℚ,
    (∀ j, C.offers (a.q + ∑ i with z i = j, D.step i)
      (a.h + ∑ i with z i = j, D.label i) (p j)) ∧ (∑ j, (p j - a.c)) ≤ b.c - a.c

/-- Definition 4.1. Every pair of finite entries admits a splitting list. By offers,
the finite entries are precisely the rows, each listed once by Table.distinct. -/
def Table.Splitting (T : Table G) : Prop :=
  ∀ ⦃q h c q' h' c'⦄, T.offers q h c → T.offers q' h' c' →
    ∃ D, T.SplittingList ⟨q,h,c⟩ ⟨q',h',c'⟩ D

end Ports

end GroupOptimization
