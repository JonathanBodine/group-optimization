import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Instances
import TrimodularIP.Contract.Outcomes

/-! # Embedding the integer objective into the earlier rational convention -/

namespace GroupOptimization.DeltaModularIP.Shared.Instance

open Matrix Polyhedra IP

variable (I : Instance)

/-- The rational encoding of the same optimization problem uses denominators one. -/
abbrev toRational : TrimodularIP.Instance :=
  ⟨I.m, I.n, I.A, I.b, ⟨I.c, fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩⟩

theorem evaluate_toRational (x : Vec ℤ I.n) :
    evaluate I.toRational.c.val x = ((I.c ⬝ᵥ x : ℤ) : ℚ) := by
  simp [evaluate,toRational,Fractions.val,dotProduct,mul_comm]

/-- No rounding or change of optimization direction occurs. -/
theorem correct_toRational (a : Answer I.n) : I.toRational.Correct a ↔ I.Correct a := by
  have e : ∀ x : Vec ℤ I.n, evaluate (Fractions.mk I.c (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)).val x =
      ((I.c ⬝ᵥ x : ℤ) : ℚ) := I.evaluate_toRational
  cases a <;> simp only [TrimodularIP.Instance.Correct,Correct,e,Int.cast_le,Int.cast_pos]

variable {I} {a : Answer I.n}

theorem Correct.infeasible_iff (h : I.Correct a) :
    a = .infeasible ↔ ¬ ∃ x : Vec ℤ I.n, I.A *ᵥ x ≤ I.b :=
  ((I.correct_toRational a).mpr h).infeasible_iff

end GroupOptimization.DeltaModularIP.Shared.Instance
