import GroupOptimization.CongruencySubmodular.MonomialProgram

/-!
# Proposition E.1. Classification of the families 𝓜(κ,η)

The case κ = 2, η = 5 already disproves the conjecture of Brakensiek, Gopi and Guruswami.
-/

noncomputable section
namespace GroupOptimization
namespace Monomial

open Finset GroupSFM.Machine

/-- Proposition E.1. The admissible cases are κ ≤ 1, κ = 2 with η ≤ 4, and κ = η = 3. -/
def Admitted (η κ : ℕ) : Prop :=
  κ ≤ 1 ∨ (κ = 2 ∧ η ≤ 4) ∨ κ = 3 ∧ η = 3

/-- Proposition E.1. The evaluator receives the dimensions, a numbering of the
coordinates by their incidence vectors, and masks selecting A and the extra bits Y.
For zero extra bits Y is the unique empty mask. -/
def evaluationInput {η m b : ℕ} {E : Finset (Finset (Fin η))} (κ : ℕ)
    (e : Fin m ≃ ↥E) (A : Finset (Finset (Fin η))) (Y : Finset (Fin b)) : Value :=
  let masks := Value.vec m fun i ↦ .mask (e i).val
  let selected := Value.mask (univ.filter fun i ↦ (e i).val ∈ A)
  .pair (.pair (.idx η) (.idx κ)) (.pair masks (.pair selected (.mask Y)))

end Monomial

namespace CongruencySubmodular

open Finset Monomial GroupSFM.Machine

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
      -- Taking b = 0 specializes this guarantee to the ordinary function on A.
      ∃ f' : Finset (Finset (Fin η)) → Finset (Fin b) → ℤ,
        Projects E (fun A Y ↦ (f' A Y : ℝ)) ∧
        ∀ {m : ℕ} (e : Fin m ≃ ↥E) (A : Finset (Finset (Fin η))), A ⊆ E →
          ∀ Y : Finset (Fin b), ∃ t,
            -- The evaluator must produce every bit of the integer from the discrete input.
            Exec silent p (evaluationInput κ e A Y) t (.signedBinary (f' A Y)) ∧
            -- m counts monomial coordinates and b counts additional binary variables.
            let s := η + κ + m + b + 2
            -- The exponents c and k bound time and register size, respectively.
            t.time ≤ s ^ c ∧ t.bits ≤ s ^ k := by
  have adm (η κ) : AdmittedDegrees η κ ↔ Admitted η κ := by
    unfold AdmittedDegrees Admitted
    tauto
  constructor
  · intro η κ hk includeEmpty E
    have repr : (∃ f, Represents E f) ↔ Realizable E := by
      unfold Realizable
      apply exists_congr
      intro f
      exact ⟨fun h ↦ ⟨fun _ hx _ hy ↦ h.1 (mem_powerset.mpr hx) (mem_powerset.mpr hy),h.2⟩,
        fun h ↦ ⟨fun _ _ hx hy ↦ h.1 _ (mem_powerset.mp hx) _ (mem_powerset.mp hy),h.2⟩⟩
    exact ⟨repr.trans ((classification hk includeEmpty).trans (adm η κ)),
      fun b ↦ (classification_with_bits hk includeEmpty (Fin b)).trans (adm η κ)⟩
  · obtain ⟨p,c,k,hp⟩ := Seed.Panel.uniform
    refine ⟨p,c,k,?_⟩
    intro η κ hk ha inc b E
    have ad := (adm η κ).mpr ha
    have rep := realizes ad inc
    refine ⟨fun A _ ↦ penalty E κ A,⟨fun A ha B hb _ _ ↦ rep.1 A ha B hb,?_⟩,?_⟩
    · intro A hA
      exact ⟨fun ⟨_,h⟩ ↦ (rep.2 A hA).mp h,fun h ↦ ⟨∅,(rep.2 A hA).mpr h⟩⟩
    · intro m e A hA Y
      let I := Seed.Panel.display κ ad e A Y
      have small (hm : I.m = 0) : I.r ≤ 1 := by
        change m = 0 at hm
        change κ ≤ 1
        by_contra! h
        let i : Fin η := ⟨0,by omega⟩
        have hi : {i} ∈ E := singles (by omega) i
        have := (e.symm ⟨{i},hi⟩).isLt
        omega
      obtain ⟨t,he,ht,hb⟩ := hp I small
      have eq : I.score = penalty E κ A := by
        obtain ⟨h₁,h₂⟩ := Seed.Panel.display_correct κ ad e hA Y
        unfold Seed.Panel.score I
        rw [h₁,h₂]
        rfl
      rw [eq] at he
      exact ⟨t,he,ht,hb⟩

end CongruencySubmodular
end GroupOptimization
