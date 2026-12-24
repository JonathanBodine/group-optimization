import TrimodularChallenges.Main
import TrimodularIP.Introduction.OptimalFace
import TrimodularIP.Introduction.UnboundedLP
import GroupOptimization.LP.Status
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding

/-!
# Reduction to linear programming for rank-order minors of magnitude at most one

The three statuses of the real LP give answers in the public integer
programming contract. The optimal alternative includes the LP bound,
and the unbounded alternative includes both required integer witnesses.
-/

namespace GroupOptimization.TrimodularIP.Introduction

open Matrix IP Polyhedra Circuits GroupConstrainedIP

variable {m n : ℕ} {A : Mat ℤ m n} {b : Vec ℤ m}

theorem lp_evaluate (c : Vec ℚ n) (z : Vec ℤ n) :
    LP.toReal c ⬝ᵥ realVec z = ((IP.evaluate c z : ℚ) : ℝ) := by
  rw [← LP.cast_int, LP.cast_dot, evaluate_eq_dot]
  rfl

theorem lp_of_integer {z : Vec ℤ n} (hz : A *ᵥ z ≤ b) :
    realMat A *ᵥ realVec z ≤ realVec b := by
  rw [← realVec_mulVec]
  intro i
  change ((A *ᵥ z) i : ℝ) ≤ (b i : ℝ)
  exact_mod_cast hz i

/-- Introduction, lines 11–15. In the unimodular case every real LP status
can be witnessed in the corresponding branch of Theorem 1.1. -/
theorem unimodularLP (I : Instance) (h : RankMinors I.A 1) :
    let P := feasible (realMat I.A) (realVec I.b)
    let c := LP.toReal I.c.val
    (¬ P.Nonempty) ∧ I.Correct .infeasible ∨
    (∃ z, I.Correct (.optimal z) ∧ ∀ y ∈ P, c ⬝ᵥ y ≤ c ⬝ᵥ realVec z) ∨
    (∃ z d, I.Correct (.unbounded z d) ∧ ∀ B : ℝ, ∃ y ∈ P, B < c ⬝ᵥ y) := by
  intro P c
  by_cases hp : P.Nonempty
  · right
    by_cases hb : ∃ B : ℝ, ∀ y ∈ P, c ⬝ᵥ y ≤ B
    · left
      obtain ⟨x,hx,ho⟩ := bounded_max (A := I.A) (b := I.b) (c := I.c.val) hp hb
      obtain ⟨z,hz,he⟩ := optimalFace_integral h hx ho
      have hopt (y) (hy : y ∈ P) : c ⬝ᵥ y ≤ c ⬝ᵥ realVec z :=
        (ho y hy).trans_eq he.symm
      refine ⟨z, ⟨hz, fun w hw ↦ ?_⟩, hopt⟩
      have hw' := hopt (realVec w) (lp_of_integer hw)
      unfold c at hw'
      rwa [lp_evaluate,lp_evaluate,Rat.cast_le] at hw'
    · right
      push Not at hb
      obtain ⟨x,hx⟩ := hp
      obtain ⟨z,hz⟩ := feasible_integral h hx
      obtain ⟨d,hd,he⟩ := improving_ray (A := I.A) (b := I.b) (c := I.c.val) hb
      rw [lp_evaluate, Rat.cast_pos] at he
      exact ⟨z,d,⟨hz,hd,he⟩,hb⟩
  exact Or.inl ⟨hp, fun z hz ↦ hp ⟨realVec z, lp_of_integer hz⟩⟩

end GroupOptimization.TrimodularIP.Introduction
