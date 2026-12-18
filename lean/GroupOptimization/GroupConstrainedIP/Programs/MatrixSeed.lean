import GroupOptimization.Minimization.Seed.Layers

/-! # Finding a unit from a nonzero matrix entry -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open Polyhedra GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}

theorem matrixIsZero (hn : Seed.SP E (fun u ↦ .idx (n u)))
    (ha : Seed.SP E (fun u ↦ .integerMatrix (A u))) :
    Seed.SP E (fun u ↦ .bit (decide (A u = 0))) := by
  refine (ha.len.all (R := fun u i ↦ ∀ j, A u i j = 0) ?_).iff fun _ ↦ Matrix.ext_iff
  intro D l hi
  have hr := (ha.pull l).get (i := Sigma.snd) hi
  refine ((hn.pull l).all (R := fun i j ↦ A i.1 i.2 j = 0) ?_).congr fun _ ↦ by congr 2
  intro F r hj
  exact ((hr.pull r).get (i := Sigma.snd) hj).isZero.iff fun _ ↦ by simp

theorem seedFromMatrix (hn : Seed.SP E (fun u ↦ .idx (n u)))
    (ha : Seed.SP E (fun u ↦ .integerMatrix (A u))) (hz : ∀ u, A u ≠ 0) :
    Seed.SP E (fun u ↦ .pair (Seed.seed true) (E.src u)) := by
  have he (u) : ∃ i, ∃ j, A u i j ≠ 0 := by
    by_contra! h
    exact hz u (Matrix.ext h)
  have hi := ha.len.selectIndex (R := fun u i ↦ ∃ j, A u i j ≠ 0) he (by
    intro D l hi
    have hr := (ha.pull l).get (i := Sigma.snd) hi
    refine ((hn.pull l).any (R := fun i j ↦ A i.1 i.2 j ≠ 0) ?_).congr fun _ ↦ by congr 2
    intro F r hj
    exact ((hr.pull r).get (i := Sigma.snd) hj).isZero.neg.iff fun _ ↦ by simp)
  have hr := ha.get (i := fun u ↦ Machine.pick (he u)) hi
  have he' (u) : ∃ j, A u (Machine.pick (he u)) j ≠ 0 := pick_spec (he u)
  have hj := hn.selectIndex (R := fun u j ↦ A u (Machine.pick (he u)) j ≠ 0) he'
    fun _ r hj ↦ ((hr.pull r).get (i := Sigma.snd) hj).isZero.neg.iff fun _ ↦ by simp
  have hx := hr.get (i := fun u ↦ Machine.pick (he' u)) hj
  have hne (u) : (A u (Machine.pick (he u)) (Machine.pick (he' u)) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (pick_spec (he' u))
  have ho : Seed.SP E (fun _ ↦ .rat 1) :=
    (hx.divQ hx hne).congr fun u ↦ congrArg Value.rat (div_self (hne u))
  exact ((Seed.Run.one E).both ho).both (Seed.Run.arg E)

end GroupOptimization.GroupConstrainedIP
