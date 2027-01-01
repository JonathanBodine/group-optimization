import GeneralDeltaIP.Paper1.Equations

/-! # Computation of the scaled equations on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

open TrimodularIP.Program

variable {D g : ℕ} {Ω : Type*} {E : Env Ω} {I : Ω → Box}

theorem integralCode {n : Ω → ℕ} {x : ∀ i, Vec ℤ (n i)}
    (u : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .fractions (whole (x i))) :=
  u.both (u.len.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [whole])

/-- The greedy scans use ranks and pivot entries alone. The raw minor bound
can consequently vary with the instance. -/
theorem Box.equationsCode (h : ∀ i, (I i).Promised D g)
    (u : SP E (fun i ↦ .integerMatrix (I i).A)) :
    SP E (fun i ↦ .integerMatrix (Box.H (h i))) := by
  let v := fun i ↦ Box.promise (h i)
  have a : SP E (fun i ↦ .mat (overQ (I i).dummy.A)) := u
  have r := a.greedyOrder a.len.empty (fun i ↦ (v i).1)
  have b : SP E (fun i ↦ .mat (overQ (Pivot.block (v i)))) := a.pickRows r
  have p : SP E (fun i ↦ .mat (overQ (Pivot.selector (v i)))) := by
    refine (a.len.identityMatrix.pickRows r).congr fun i ↦ congrArg Value.mat ?_
    ext j k
    simp [Pivot.selector, Pivot.rows, overQ, Matrix.one_apply]
  have inv := b.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Pivot.nonsingular (v i)))
  have diag := a.len.identityMatrix.matrixScale inv.fst
  have prod := (a.matrixMul inv.snd b.len).matrixMul p a.len
  have residual : SP E (fun i ↦ .mat (overQ (Pivot.K (v i)))) := by
    simp_rw [Pivot.cast_K]
    refine a.len.vec fun _ l hi ↦ (a.len.pull l).vector fun _ t hj ↦ ?_
    exact ((((diag.pull l).line hi).pull t).entry hj).subQ
      ((((prod.pull l).line hi).pull t).entry hj)
  exact residual.pickRows (residual.greedyOrder residual.len.empty (fun i ↦ Pivot.rank_K (v i)))

theorem Box.dataCode (h : ∀ i, (I i).Promised D g) (u : SP E (fun i ↦ (I i).input)) :
    SP E (fun i ↦ (Box.data (h i)).input) := by
  have v := u.snd.snd
  have a := v.snd.fst
  have t := equationsCode h v.fst
  have scaled : SP E (fun i ↦ .integerMatrix (Box.T (h i))) :=
    (t.matrixScale (factors a)).congr fun i ↦ congrArg Value.mat (overT (h i)).symm
  have b := t.matrixVecZ (clearProgram a)
  have w := v.snd.snd
  exact u.snd.fst.both (scaled.both (b.both
    (w.fst.both (w.snd.fst.both (integralCode (negProgram w.snd.snd))))))

theorem Box.dataAct (h : ∀ i, (I i).Promised D g) (u : Act E (fun i ↦ (I i).input)) :
    Act E (fun i ↦ (Box.data (h i)).input) :=
  mapAct u.fst u fun _ x ↦ dataCode h x

end GroupOptimization.GeneralDeltaIP.Paper.S1
