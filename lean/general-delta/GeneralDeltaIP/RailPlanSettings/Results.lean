import GeneralDeltaChallenges.RailPlanEqual

/-! # Allocating three occurrences and the unused tracks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

theorem settingExists : SettingExists := by
  intro T eq
  by_cases crowded : ∃ a b, a ≠ b ∧ axis T a b
  · obtain ⟨a,b,diff,same⟩ := crowded
    by_cases single : ∀ c, axis T c a
    · refine ⟨a,0,⟨⟨by decide,Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
        fun i ↦ (0,i),fun i j e ↦ congrArg Prod.snd e,fun i ↦ le_rfl,fun i ↦ single i⟩⟩⟩
    push Not at single
    obtain ⟨c,away⟩ := single
    refine ⟨a,1,⟨⟨by decide,fun _ ↦ c,fun _ ↦ away,
      fun i j h ↦ (h (Subsingleton.elim i j)).elim, ![(0,a),(0,b),(1,a)],?_,?_,?_⟩⟩⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [diff,diff.symm]
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i
      · exact eq.refl _
      · exact eq.symm same
      · exact eq.refl _
  · have sep : ∀ a b, a ≠ b → ¬axis T a b := fun a b e h ↦ crowded ⟨a,b,e,h⟩
    refine ⟨0,2,⟨⟨by decide,![1,2],?_,?_, fun i ↦ (i.castSucc,0),
      fun i j e ↦ Fin.castSucc_injective _ (congrArg Prod.fst e),?_,fun _ ↦ eq.refl _⟩⟩⟩
    · intro i
      apply sep
      fin_cases i <;> decide
    · intro i j h
      apply sep
      fin_cases i <;> fin_cases j <;> first | decide | exact (h rfl).elim
    · intro i
      exact Nat.le_of_lt_succ i.isLt

end GroupOptimization.GeneralDeltaIP.RailPlan
