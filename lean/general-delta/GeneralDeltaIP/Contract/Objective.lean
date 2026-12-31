import GeneralDeltaChallenges.Main
import TrimodularIP.Contract.Outcomes

/-! # Embedding the integer objective into the earlier rational convention -/

namespace GroupOptimization.GeneralDeltaIP.Instance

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

theorem Correct.unbounded_iff (h : I.Correct a) :
    (∃ x d, a = .unbounded x d) ↔
      ∀ B : ℤ, ∃ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b ∧ B < I.c ⬝ᵥ y := by
  refine ((I.correct_toRational a).mpr h).unbounded_iff.trans ?_
  constructor
  · intro hu B
    obtain ⟨y,hy,hB⟩ := hu B
    rw [evaluate_toRational,Int.cast_lt] at hB
    exact ⟨y,hy,hB⟩
  intro hu B
  obtain ⟨b,hb⟩ := exists_int_gt B
  obtain ⟨y,hy,hyb⟩ := hu b
  refine ⟨y,hy,?_⟩
  rw [evaluate_toRational]
  exact hb.trans (Int.cast_lt.mpr hyb)

theorem Correct.optimal_iff (h : I.Correct a) :
    (∃ x, a = .optimal x) ↔ (∃ x : Vec ℤ I.n, I.A *ᵥ x ≤ I.b) ∧
      ∃ B : ℤ, ∀ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b → I.c ⬝ᵥ y ≤ B := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,h.1⟩,_,h.2⟩
  rintro ⟨hf,B,hB⟩
  cases a with
  | infeasible => exact ((h.infeasible_iff.mp rfl) hf).elim
  | optimal x => exact ⟨x,rfl⟩
  | unbounded x d =>
    obtain ⟨y,hy,hlt⟩ := h.unbounded_iff.mp ⟨x,d,rfl⟩ B
    exact (hlt.not_ge (hB y hy)).elim

end GroupOptimization.GeneralDeltaIP.Instance
