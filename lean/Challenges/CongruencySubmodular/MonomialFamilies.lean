module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Monomials

/-!
# Proposition E.1. Classification of the families 𝓜(κ,η)

The case κ = 2, η = 5 already disproves the conjecture of Brakensiek, Gopi and Guruswami.
-/

@[expose] public section

noncomputable section
namespace GroupOptimization
namespace Monomial

open Finset GroupSFM.Machine

/-- Appendix E. The set 𝓔 consists of all monomials on [η] of degree at most κ, with ∅
included precisely when the flag is true. -/
def coordinates (η κ : ℕ) (includeEmpty : Bool) : Finset (Finset (Fin η)) :=
  univ.filter fun S ↦ S.card ≤ κ ∧ (includeEmpty = true ∨ S.Nonempty)

/-- Proposition E.1. The admissible cases are κ ≤ 1, κ = 2 with η ≤ 4, and κ = η = 3. -/
def Admitted (η κ : ℕ) : Prop :=
  κ ≤ 1 ∨ (κ = 2 ∧ η ≤ 4) ∨ κ = 3 ∧ η = 3

/-- Proposition E.1. The evaluator receives the dimensions, a numbering of the
monomials by their incidence vectors, and masks selecting A and the extra bits Y.
For zero extra bits Y is the unique empty mask. -/
def evaluationInput {η m b : ℕ} {E : Finset (Finset (Fin η))} (κ : ℕ)
    (e : Fin m ≃ ↥E) (A : Finset (Finset (Fin η))) (Y : Finset (Fin b)) : Value :=
  let masks := Value.vec m fun i ↦ .mask (e i).val
  let selected := Value.mask (univ.filter fun i ↦ (e i).val ∈ A)
  .pair (.pair (.idx η) (.idx κ)) (.pair masks (.pair selected (.mask Y)))

end Monomial

namespace CongruencySubmodular

open Monomial GroupSFM.Machine

/-- Proposition E.1 (Classification of the families 𝓜(κ,η)). A submodular strict
sublevel representation exists exactly when κ ≤ 1, κ = 2 with η ≤ 4, or κ = η = 3.
Each of these cases admits an integer-valued polynomial-time evaluator. Both results
hold with or without the empty monomial and with any finite number of additional
bits minimized over. -/
theorem monomialFamilies :
    (∀ η κ : ℕ, κ ≤ η → ∀ includeEmpty : Bool,
      let E := coordinates η κ includeEmpty
      ((∃ f, Represents E f) ↔ Admitted η κ) ∧
      ∀ b : ℕ, (∃ f' : Finset (Finset (Fin η)) → Finset (Fin b) → ℝ, Projects E f') ↔
        Admitted η κ) ∧
    ∃ (p : Code) (c k : ℕ), ∀ η κ : ℕ, κ ≤ η → Admitted η κ →
      ∀ (includeEmpty : Bool) (b : ℕ),
      let E := coordinates η κ includeEmpty
      -- Taking b = 0 specializes this guarantee to a function of A alone.
      ∃ f' : Finset (Finset (Fin η)) → Finset (Fin b) → ℤ,
        Projects E (fun A Y ↦ (f' A Y : ℝ)) ∧
        ∀ {m : ℕ} (e : Fin m ≃ ↥E) (A : Finset (Finset (Fin η))), A ⊆ E →
          ∀ Y : Finset (Fin b), ∃ t,
            -- The evaluator must produce every bit of the integer from the discrete input.
            Exec silent p (evaluationInput κ e A Y) t (.signedBinary (f' A Y)) ∧
            -- m counts the monomials in E and b counts additional binary variables.
            let s := η + κ + m + b + 2
            -- The exponents c and k bound time and register size, respectively.
            t.time ≤ s ^ c ∧ t.bits ≤ s ^ k := by
  sorry

end CongruencySubmodular
end GroupOptimization
