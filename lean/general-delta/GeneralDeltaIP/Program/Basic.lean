import GeneralDeltaChallenges.Programs
import TrimodularIP.Program

/-! # Constructing programs from uniformly bounded machine operations -/

namespace GroupOptimization.GeneralDeltaIP

open Polyhedra IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program

theorem SolvesOn.restrict {P Q : Instance → Prop} (h : SolvesOn P) (sub : ∀ I, Q I → P I) :
    SolvesOn Q := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun I hi ↦ run I (sub I hi)⟩

theorem solvableAt_iff (Δ : ℕ) : SolvableAt Δ ↔ SolvesOn (fun I ↦ I.Promised Δ) := Iff.rfl

namespace Program

/-- Only the numbers of rows and columns are needed to bound the word count. -/
theorem inputWords :
    Time (fun I : Instance ↦ I.m + I.n) (fun I ↦ I.input.words) := by
  let sz := fun I : Instance ↦ I.m + I.n
  have hm : Time sz Instance.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time sz Instance.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  simp only [Instance.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (mat.add ((rhs.add row).add (.const 1))).add (.const 1)

/-- Compile a uniform procedure on arbitrary input families. Paper II supplies
the simultaneous time and width bounds, and checks that no oracle is used. -/
theorem finish {P : Instance → Prop}
    (solve : ∀ {Ω : Type} {E : Env Ω} {I : Ω → Instance},
      Act E (fun i ↦ (I i).input) → (∀ i, P (I i)) →
      Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a) :
    SolvesOn P := by
  let Ω := {I : Instance // P I}
  let N := fun i : Ω ↦ i.val.m + i.val.n
  let src := fun i : Ω ↦ i.val.input
  have words : Time N (fun i ↦ (src i).words) := inputWords.pull (fun i : Ω ↦ i.val)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,hout,ok⟩ := solve (I := fun i : Ω ↦ i.val) arg (fun i ↦ i.2)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i result ↦ ∃ a, result = .ipAnswer a ∧ i.val.Correct a) hout ok
  exact ⟨q,d,e,fun I h ↦ run ⟨I,h⟩⟩

end Program

end GroupOptimization.GeneralDeltaIP
