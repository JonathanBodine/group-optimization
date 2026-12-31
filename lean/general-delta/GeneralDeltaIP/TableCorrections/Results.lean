import GeneralDeltaChallenges.TableMerge
import GeneralDeltaIP.TableUniform.Results
import GeneralDeltaIP.TableRows.Results

/-! # Combining the corrections for distinct tuples of errors -/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Relations

theorem corrections : Corrections := by
  intro E I C J _ _ p onCols tag f k each
  choose g bound zero using each
  let pattern (i : I) (j : J) := entry (f - g j) i
  have few : (Set.range pattern).ncard ≤ (2 ^ k) ^ Fintype.card J :=
    fewErrors (fun j ↦ f - g j) k bound
  let group (v : J → Bits E) := {i | pattern i = v}
  have consistent (v) (i) (hi : i ∈ group v) (j) (e) (h : Denied p onCols tag j i e) :
      entry f i e = v j e := by
    rw [← show pattern i = v from hi]
    change entry f i e = entry f i e - entry (g j) i e
    rw [zero j i e h,sub_zero]
  choose fix small agree using fun v ↦
    uniform p onCols tag (entry f) v (group v) (consistent v)
  let c (i : I) := fix (pattern i) i
  refine ⟨c,?_,fun i ↦ agree (pattern i) i rfl⟩
  have count (Y : Set (J → Bits E)) (fin : Y.Finite) :
      (c '' (pattern ⁻¹' Y)).ncard ≤ Y.ncard * 2 ^ Fintype.card J := by
    induction Y,fin using Set.Finite.induction_on with
    | empty => simp
    | @insert v Y fresh finY ih =>
      have cover : c '' (pattern ⁻¹' insert v Y) ⊆
          fix v '' group v ∪ c '' (pattern ⁻¹' Y) := by
        rintro _ ⟨i,hi,rfl⟩
        rcases Set.mem_insert_iff.mp hi with eq | mem
        · exact .inl ⟨i,eq,by simp [c,eq]⟩
        exact .inr ⟨i,mem,rfl⟩
      rw [Set.ncard_insert_of_notMem fresh finY,add_mul,one_mul,add_comm]
      exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add (small v) ih))
  have total := count _ (Set.finite_range pattern)
  rw [Set.preimage_range,Set.image_univ] at total
  exact total.trans (Nat.mul_le_mul_right _ few)

end GroupOptimization.GeneralDeltaIP.TableEdit
