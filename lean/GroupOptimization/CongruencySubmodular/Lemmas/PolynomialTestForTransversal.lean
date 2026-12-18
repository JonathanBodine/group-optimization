import GroupOptimization.Local.Polynomial
import GroupOptimization.CongruencySubmodular.Data.Families

/-!
# Section 4. The exact bound for groups of prime-power order
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open MvPolynomial

/-- Lemma 4.2. The coordinates of z(X) are the absence indicators over K. -/
def absence {V K : Type*} [DecidableEq V] [Field K] (X : Finset V) (v : V) : K :=
  if v ∈ X then 0 else 1

/-- Lemma 4.2 (Polynomial test for a transversal). A polynomial equal to one
at z(∅) and zero on the absence vectors of all nonempty subunions gives
a transversal of size at most its total degree. -/
theorem polynomialTestForTransversal (V K : Type*) [Fintype V] [DecidableEq V] [Field K]
    (𝓕 : Finset (Finset V)) (_members : ∀ X ∈ 𝓕, X.Nonempty) (Ψ : MvPolynomial V K)
    (atEmpty : eval (absence ∅) Ψ = 1)
    (vanishes : ∀ A ⊆ 𝓕, A.Nonempty → eval (absence (A.biUnion id)) Ψ = 0) :
    ∃ P : Finset V, P.card ≤ Ψ.totalDegree ∧ ∀ X ∈ 𝓕, (X ∩ P).Nonempty :=
  Positive.Local.polynomial_transversal (P := Ψ) (R := 𝓕)
    (atEmpty.trans_ne one_ne_zero) vanishes

end GroupOptimization.CongruencySubmodular
