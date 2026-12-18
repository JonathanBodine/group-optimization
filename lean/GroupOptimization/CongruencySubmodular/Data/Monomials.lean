module

public import Mathlib
public import GroupOptimization.CongruencySubmodular.Data.Families

/-!
# Families of monomials and strict sublevel sets (Appendix E)
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.Monomial

variable {V U : Type*} [DecidableEq V] [DecidableEq U]

/-- Appendix E. Φ(X) consists of the monomials in E whose variables all belong to X. -/
def Φ (E : Finset (Finset V)) (X : Finset V) := E.filter fun S ↦ S ⊆ X

/-- Appendix E. Membership of A in the family of all Φ(X) for the given coordinates E. -/
def InMonomialFamily (E A : Finset (Finset V)) : Prop := ∃ X, Φ E X = A

/-- Proposition E.1. Submodularity on all subfamilies of E, with the prescribed strict
sublevel set. The function's values outside the power set of E are immaterial. -/
def Represents (E : Finset (Finset V)) (f : Finset (Finset V) → ℝ) : Prop :=
  GroupSFM.SubmodularOn E.powerset f ∧
  ∀ A ⊆ E, f A < 0 ↔ InMonomialFamily E A

/-- Proposition E.1 and Corollary E.3. The submodular inequality holds jointly in
the monomials and the additional bits indexed by U. For finite U the minimum over
the extra bits is negative exactly when some choice Y gives a negative value. -/
def Projects (E : Finset (Finset V)) (f' : Finset (Finset V) → Finset U → ℝ) : Prop :=
  (∀ A ⊆ E, ∀ B ⊆ E, ∀ Y Z,
    f' (A ∩ B) (Y ∩ Z) + f' (A ∪ B) (Y ∪ Z) ≤ f' A Y + f' B Z) ∧
  ∀ A ⊆ E, (∃ Y, f' A Y < 0) ↔ InMonomialFamily E A

end GroupOptimization.Monomial
