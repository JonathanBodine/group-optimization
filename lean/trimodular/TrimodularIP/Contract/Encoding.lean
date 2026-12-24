import TrimodularChallenges.Main

/-! # Faithfulness of the input and answer encodings of Theorem 1.1 -/

namespace GroupOptimization.TrimodularIP

open Polyhedra IP GroupSFM.Machine

private theorem integerVector_eq {n : ℕ} {x y : Vec ℤ n} :
    Value.integerVector x = Value.integerVector y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have e := eq_of_heq (Value.vec.inj h).2
  funext j
  exact Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun e j))

/-- The right hand side and numerator lengths recover both dimensions,
even for an empty matrix. Fraction presentations are preserved verbatim. -/
theorem Instance.input_injective : Function.Injective Instance.input := by
  rintro ⟨m,n,A,b,⟨u,v,hv⟩⟩ ⟨m',n',A',b',⟨u',v',hv'⟩⟩ h
  obtain ⟨hA,hb,hu,hd⟩ := show Value.integerMatrix A = Value.integerMatrix A' ∧
      Value.integerVector b = Value.integerVector b' ∧
      Value.integerVector u = Value.integerVector u' ∧
      Value.rats (fun j ↦ (v j : ℚ)) = Value.rats (fun j ↦ (v' j : ℚ)) from by
    simpa only [Instance.input, Value.fractions, Value.pair.injEq] using h
  have hm : m = m' := (Value.vec.inj hb).1
  have hn : n = n' := (Value.vec.inj hu).1
  subst m' n'
  have mat : A = A' := by
    have e := eq_of_heq (Value.vec.inj hA).2
    exact Matrix.ext fun i j ↦ congrFun (integerVector_eq.mp (congrFun e i)) j
  have den : v = v' := by
    have e := eq_of_heq (Value.vec.inj hd).2
    exact funext fun j ↦ Nat.cast_injective (R := ℚ) (Value.rat.inj (congrFun e j))
  obtain rfl := integerVector_eq.mp hb
  obtain rfl := integerVector_eq.mp hu
  subst A' v'
  rfl

/-- The tags distinguish all three outcomes, including empty witnesses. -/
theorem answer_injective {n : ℕ} : Function.Injective (@Value.ipAnswer n) := by
  intro x y h
  cases x <;> cases y <;> simp [Value.ipAnswer, integerVector_eq] at h ⊢ <;> assumption

end GroupOptimization.TrimodularIP
