import GeneralDeltaIP.AstraMain.Rank

/-! # Theorem 1.1. Strongly polynomial labelled Δ-modular integer programming -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program

private theorem words {Ω : Type} {I : Ω → Labelled} {Δ g : ℕ}
    (h : ∀ i, (I i).Promised Δ g) :
    Time (fun i ↦ (I i).m + (I i).n) (fun i ↦ (I i).input.words) := by
  let J : Ω → Center.Data := fun i ↦ ⟨(I i).m, (I i).n, (I i).L,
    ⟨(I i).A, (I i).b, fun _ ↦ none, fun _ ↦ none⟩, (I i).c⟩
  let M := fun i ↦ (I i).m + (I i).n
  have n : Time M M := Small.base
  have size : Time M (fun i ↦ (J i).size) :=
    (n.add (.const g)).mono fun i ↦ Nat.add_le_add le_rfl (h i).2
  obtain ⟨k,t⟩ := centerInputWords
  have time : Time M (fun i ↦ (J i).input.words) :=
    ((size.add (.const 2)).pow k).mono fun i ↦ by simpa using t (J i) 0 trivial
  refine (time.add (.const 12)).mono fun i ↦ ?_
  simp only [Labelled.input, J, Center.Data.input, Value.words]
  omega

/-- It suffices to compile for every small family. Otherwise a counterexample
for each program and pair of exponents would itself form a small family. -/
theorem labelledAt_of_box {Δ g : ℕ} (hΔ : 1 ≤ Δ)
    (solve : Paper.S1.BoxSolverAt Δ (Δ * g)) : LabelledAt Δ g := by
  by_contra h
  unfold LabelledAt at h
  push Not at h
  let Ω := ICode × ℕ × ℕ
  choose I hp bad using fun i : Ω ↦ h i.1 i.2.1 i.2.2
  let N := fun i ↦ (I i).m + (I i).n
  let src := fun i ↦ (I i).input
  have hw := words (I := I) hp
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,ho,ok⟩ := Labelled.algorithm (I := I) hΔ solve arg hp
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i y ↦ ∃ a, y = .ipAnswer a ∧ (I i).Correct a) ho ok
  exact bad (q,d,e) (run (q,d,e))

theorem labelledIP : LabelledIP := by
  intro Δ g hΔ hg
  exact labelledAt_of_box hΔ (Paper.S1.boxSolver Δ (Δ * g) hΔ (Nat.mul_pos hΔ hg))

end GroupOptimization.GeneralDeltaIP.Astra
