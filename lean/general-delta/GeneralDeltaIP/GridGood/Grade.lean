import GeneralDeltaChallenges.GridRobust
import GeneralDeltaIP.FlagLipschitz.Results
import GeneralDeltaIP.Flags.Grade

/-! # Agreement on a grade of a sufficiently long flag -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open GroupOptimization.GeneralDeltaIP.Flag Binary Module Finset Replication
open scoped Classical

variable {K E : Type} [Field K] {U V : Submodule K (E → K)}

theorem good_grade [Fintype E] {F : ℕ → Set E} {r : ℕ} (mono : Monotone F)
    (start : F 0 = ∅) (stop : F r = Set.univ) (small : 2 * distance U V < r) :
    ∃ i < r, grade U (F i) (F (i+1)) = grade V (F i) (F (i+1)) := by
  by_contra! bad
  have loss (i) (hi : i ∈ range r) :
      1 + 2 * finrank K (grade (U ⊓ V) (F i) (F (i+1))) ≤
        finrank K (grade U (F i) (F (i+1))) + finrank K (grade V (F i) (F (i+1))) := by
    have subU : grade (U ⊓ V) (F i) (F (i+1)) ≤ grade U (F i) (F (i+1)) :=
      project_mono (inf_le_inf inf_le_left le_rfl) _
    have subV : grade (U ⊓ V) (F i) (F (i+1)) ≤ grade V (F i) (F (i+1)) :=
      project_mono (inf_le_inf inf_le_right le_rfl) _
    have a := Submodule.finrank_mono subU
    have b := Submodule.finrank_mono subV
    by_contra! low
    exact bad i (mem_range.mp hi) ((Submodule.eq_of_le_of_finrank_le subU (by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_le subV (by omega)))
  have total := Finset.sum_le_sum loss
  simp only [sum_add_distrib,← mul_sum,sum_finrank_grade _ mono start stop,
    sum_const,card_range,smul_eq_mul,mul_one] at total
  unfold distance at small
  omega

theorem minor_of_grade {A B : Set E} (sub : A ⊆ B) {L : Type}
    (e : L ≃ ↥(B \ A)) : HasMinor U (copies (grade U A B) e) := by
  let R := {i : B | i.val ∉ A}
  let f : ↥(B \ A) ≃ R :=
    { toFun := fun i ↦ ⟨⟨i.val,i.property.1⟩,i.property.2⟩
      invFun := fun i ↦ ⟨i.val.val,i.val.property,i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨_,_,(Minor.refl.project B).sectionSpace R,e.trans f,?_⟩
  rw [grade_eq_section_project U sub, copies_comp]
  rfl

end GroupOptimization.GeneralDeltaIP.Grid
