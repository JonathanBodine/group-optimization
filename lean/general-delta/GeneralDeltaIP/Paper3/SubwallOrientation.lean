import GeneralDeltaIP.Paper3.SubwallMask

/-!
# Greedy extension of orientation decisions
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {I : Type} {P Q : Submodule ℚ (I → ℚ)} {x y : I → ℚ} {s : I → Bool}

variable [Fintype I]

theorem trial_complete {C : Finset I}
    (possible : ∃ b, Q = P.map (RationalWall.turn b)) (ok : trial P Q s C) :
    ∃ b, Q = P.map (RationalWall.turn b) ∧ ∀ i ∈ C, b i = s i := by
  obtain ⟨b,eq⟩ := possible
  obtain ⟨x,hx,exact'⟩ := ok
  have stable := (back_sends eq).comp hx
  refine ⟨reversed b (scalar b * x),eq.trans (mask b stable).symm,?_⟩
  intro i hi
  cases h : b i <;> cases g : s i <;> norm_num [reversed,exact' i hi,scalar,h,g]

theorem extend_list (possible : ∃ b, Q = P.map (RationalWall.turn b)) (A : List I) :
    ∃ b, Q = P.map (RationalWall.turn b) ∧ ∀ i ∈ A, b i = signs P Q A i := by
  induction A with
  | nil =>
    obtain ⟨b,eq⟩ := possible
    exact ⟨b,eq,by simp⟩
  | cons i rest ih =>
    let t := Function.update (signs P Q rest) i false
    by_cases ok : trial P Q t (insert i rest.toFinset)
    · obtain ⟨b,eq,same⟩ := trial_complete possible ok
      refine ⟨b,eq,?_⟩
      intro e he
      simpa only [signs,t,ite_eq_left ok] using same e (by simpa using he)
    obtain ⟨b,eq,agree⟩ := ih
    have must : b i = true := by
      by_contra neg
      have wrong : trial P Q t (insert i rest.toFinset) := by
        refine ⟨scalar b,signed_sends eq,?_⟩
        intro j hj
        by_cases same : j = i
        · subst j
          simp [scalar,t,Bool.eq_false_iff.mpr neg]
        have present : j ∈ rest := by simpa [same] using hj
        simp [scalar,t,same,agree j present]
      exact ok wrong
    refine ⟨b,eq,?_⟩
    intro j hj
    change b j = (if trial P Q t (insert i rest.toFinset) then t else
      Function.update (signs P Q rest) i true) j
    rw [ite_eq_right ok]
    rcases List.mem_cons.mp hj with rfl|h
    · simpa using must
    by_cases same : j = i
    · simp [same,must]
    simp [same,agree j h]

theorem orientationTest : OrientationTest := by
  intro I _ P Q possible
  obtain ⟨b,eq,same⟩ := extend_list possible Finset.univ.toList
  exact eq.trans (congrArg (fun s ↦ P.map (RationalWall.turn s)) (funext fun i ↦ same i (by simp)))

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
