import GroupOptimization.Minimization.Lists

/-!
# Compiling fixed finite tables to arithmetic programs

A deterministic machine has a fixed transition table. A row of the
table selects a program for a single fixed action. These finite tests
and branches are compiled into the ordinary register language.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

variable {Ω α : Type*} {E : Env Ω} {n : ℕ}

theorem finiteBranch [Fintype α] [DecidableEq α] {key : Ω → α}
    {body : α → Ω → Value}
    (test : ∀ a, SP E (fun u ↦ .bit (decide (key u = a))))
    (row : ∀ a, SP E (body a)) :
    SP E (fun u ↦ body (key u) u) := by
  suffices h : ∀ s : Finset α, SP E
      (fun u ↦ if key u ∈ s then body (key u) u else .bit false) from
    (h Finset.univ).congr fun u ↦ by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (no E).congr fun u ↦ by simp
  | @insert a s _ ih =>
    refine ((test a).ite (row a) ih).congr fun u ↦ ?_
    by_cases h : key u = a <;> simp [h]

theorem fixedVector {v : Ω → Fin n → Value}
    (body : ∀ i, SP E (fun u ↦ v u i)) :
    SP E (fun u ↦ .vec n (v u)) := by
  refine (const E n).vec fun D l hi ↦ ?_
  refine finiteBranch (key := fun j ↦ j.2) (body := fun i j ↦ v j.1 i)
    (fun i ↦ (hi.eq (const D i.val)).iff fun u ↦ Fin.ext_iff.symm)
    (fun i ↦ ((body i).pull l).forget)

theorem fixedAll {P : Ω → Fin n → Prop} [∀ u i, Decidable (P u i)]
    (body : ∀ i, SP E (fun u ↦ .bit (decide (P u i)))) :
    SP E (fun u ↦ .bit (decide (∀ i, P u i))) := by
  have hv := fixedVector (v := fun u i ↦ .bit (decide (P u i))) body
  exact (const E n).all fun _ l hi ↦
    (hv.pull l).get (i := fun i ↦ i.2) hi

theorem fixedBits (E : Env Ω) (v : List Bool) :
    SP E (fun _ ↦ .list Value.bit v) := by
  refine fixedVector fun i ↦ ?_
  cases v.get i
  · exact no E
  · exact yes E

end GroupOptimization.GroupSFM.Machine.Run
