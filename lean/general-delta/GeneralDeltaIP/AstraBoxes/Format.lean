import GeneralDeltaChallenges.AstraBoxes
import GeneralDeltaIP.Paper1.Assembly
import GeneralDeltaIP.Paper6.Masked

/-! # Box input conversion. Compute an integral column basis without a rank promise -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.RawBox

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice GroupConstrainedIP.Certificates TrimodularIP.Program

variable (I : RawBox)

def independent := basis I.Bᵀ

theorem independent_ok : Cap.Presents I.independentᵀ (Cap.rowSpace I.B) := by
  simpa only [independent, transpose_transpose] using basis_ok I.Bᵀ

theorem preliminary : (I.view I.independent).Promised (Cap.rho (Cap.rowSpace I.B)) I.L.m := by
  refine ⟨I.independent_ok.1, ?_, le_rfl⟩
  change Cap.AtMost (Cap.rowSpace I.independentᵀ) _
  rw [I.independent_ok.2, ← Cap.rho_le_iff]

structure Columns (n : ℕ) where
  r : ℕ
  mat : Mat ℤ n r

def convert : Columns I.n :=
  if I.equations then ⟨_, (Box.H I.preliminary)ᵀ⟩ else ⟨_, I.independent⟩

def normal := I.view I.convert.mat

theorem convert_ok : Cap.Presents I.convert.matᵀ I.space := by
  unfold convert space
  cases he : I.equations
  · exact I.independent_ok
  · have h := Box.present I.preliminary
    change Cap.Presents _ (Binary.dual (Cap.rowSpace I.independentᵀ)) at h
    rw [I.independent_ok.2, Cap.dual_rowSpace] at h
    exact h

theorem normal_space : I.normal.space = I.space := I.convert_ok.2

variable {I} {D g : ℕ}

theorem promise (h : I.Promised D g) : I.normal.Promised D g :=
  ⟨I.convert_ok.1, I.normal_space.symm ▸ h.1, h.2⟩

theorem correct (I : RawBox) (a : Answer I.n) : I.normal.Correct a ↔ I.Correct a := by
  cases a <;> simp only [Box.Correct, Box.Feasible, Box.Direction, normal_space, Correct,
    Feasible, Direction] <;> exact Iff.rfl

variable {Ω : Type*} {E : Env Ω}

-- As in Paper.S1.Box.equationsCode, with both dummy promises allowed
-- to vary. The code only evaluates ranks and entries.
theorem annihilator {D g : Ω → ℕ} {I : Ω → Box} (h : ∀ i, (I i).Promised (D i) (g i))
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

variable {U : Ω → RawBox}

theorem basisCode (n : SP E (fun i ↦ .idx (U i).n))
    (z : SP E (fun i ↦ .pair (.bit (U i).equations) (.integerMatrix (U i).B))) :
    SP E (fun i ↦ .integerMatrix (U i).convert.mat) := by
  have v : SP E (fun i ↦ .mat (overQ (U i).B)) := z.snd
  have b : SP E (fun i ↦ .integerMatrix (U i).independent) :=
    (v.pickRows (v.greedyOrder v.len.empty fun _ ↦ rfl)).transposed n
  have h := annihilator (I := fun i ↦ (U i).view (U i).independent)
    (D := fun i ↦ Cap.rho (Cap.rowSpace (U i).B)) (g := fun i ↦ (U i).L.m)
    (fun i ↦ (U i).preliminary) b
  exact (z.fst.holds.ite (h.transposed n) b).congr fun i ↦ by
    unfold convert
    cases (U i).equations <;> rfl

theorem convertCode (a : SP E (fun i ↦ (U i).input)) :
    SP E (fun i ↦ .integerMatrix (U i).convert.mat) :=
  basisCode (U := U) a.snd.snd.snd.fst.fst.len a.snd.snd.fst

theorem convertAct (a : Act E (fun i ↦ (U i).input)) :
    Act E (fun i ↦ (U i).normal.input) :=
  a.fst.pair (a.snd.fst.pair
    ((mapAct a.fst a fun _ x ↦ convertCode (U := U) x).pair a.snd.snd.snd))

end GroupOptimization.GeneralDeltaIP.Astra.RawBox
