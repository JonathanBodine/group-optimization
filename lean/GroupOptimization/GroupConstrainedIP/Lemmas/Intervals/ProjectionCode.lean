import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Optimum

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

universe v
variable {Ω : Type v} {E : Env Ω} {r k h : Ω → ℕ}
  {M : ∀ i, Mat ℤ (r i) (k i)} {N : ∀ i, Mat ℤ (k i) (h i)}
  {X : ∀ i, Mat ℤ (k i) (k i)} {B : ∀ i, Vec ℤ (r i)}
  {V : ∀ i, Fin (r i) → Fractions (k i)} {W : ∀ i, Fractions (k i)}
  {C : ∀ i, Fractions (r i)} {L U : ∀ i, Vec (Option ℤ) (k i)}

theorem product (ha : SP E (fun i ↦ .integerMatrix (M i))) (hb : SP E (fun i ↦ .integerMatrix (N i)))
    (hh : SP E (fun i ↦ .idx (h i))) :
    SP E (fun i ↦ .integerMatrix (M i * N i)) := by
  have a : SP E (fun i ↦ .mat (overQ (M i))) := ha
  have b : SP E (fun i ↦ .mat (overQ (N i))) := hb
  have f : SP E (fun i ↦ .mat (overQ (M i) * overQ (N i))) := by
    refine a.len.vec fun D l hi ↦ (hh.pull l).vector fun F u hj ↦ ?_
    exact (((a.pull l).line hi).pull u).dot ((b.pull (u.trans l)).matrixColumn hj)
  exact f.congr fun i ↦ congrArg Value.mat (castMM _ _).symm

theorem scale {t : Ω → ℤ} (ha : SP E (fun i ↦ .integerMatrix (M i)))
    (ht : SP E (fun i ↦ .rat (t i))) : SP E (fun i ↦ .integerMatrix (t i • M i)) := by
  have a : SP E (fun i ↦ .mat (overQ (M i))) := ha
  refine a.len.vec fun D l hi ↦ ?_
  have row := (a.pull l).line hi
  refine row.len.vector fun F u hj ↦ ?_
  exact ((ht.pull (u.trans l)).mulQ ((row.pull u).entry hj)).congr fun _ ↦ by simp [overQ]

theorem adjointProgram (ha : SP E (fun i ↦ .integerMatrix (X i))) :
    SP E (fun i ↦ .integerMatrix (X i).adjugate) := by
  have a : SP E (fun i ↦ .mat (overQ (X i))) := ha
  have e (i) : overQ (X i).adjugate = (overQ (X i)).adjugate :=
    RingHom.map_adjugate (Int.castRingHom ℚ) _
  change SP E (fun i ↦ .mat (overQ (X i).adjugate))
  simp only [e]
  refine a.len.vec fun D l hi ↦ (a.len.pull l).vector fun F u hj ↦ ?_
  have A := a.pull (u.trans l)
  refine Run.determinant (E := F) (A := fun i ↦ (overQ (X i.1.1))ᵀ.updateCol i.2
    (Pi.single i.1.2 1)) ?_
  refine A.len.vec fun J p hv ↦ (A.len.pull p).vector fun K q hw ↦ ?_
  have test := ((hi.pull u).pull p).eqFin hv
  have t := (test.ite (Run.oneQ J) (Run.zeroQ J)).pull q
  have z := (((A.pull p).pull q).line hw).entry (hv.pull q)
  exact (((hj.pull p).pull q).eqFin hw).ite t z |>.congr fun i ↦ by
    simp only [Matrix.updateCol_apply,Pi.single_apply,transpose_apply]
    split_ifs <;> grind

theorem projection (ha : SP E (fun i ↦ .integerMatrix (M i))) (hk : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .integerMatrix (residual (M i))) := by
  have a : SP E (fun i ↦ .mat (overQ (M i))) := ha
  have tr : SP E (fun i ↦ .integerMatrix (M i)ᵀ) :=
    hk.vec fun _ l hi ↦ (a.pull l).matrixColumn hi
  have gram := product tr ha hk
  have num := product (adjointProgram gram) tr a.len
  have y : SP E (fun i ↦ .mat (overQ (M i * (((M i)ᵀ * M i).adjugate * (M i)ᵀ)))) :=
    product ha num a.len
  have h := weightProgram ha hk
  refine a.len.vec fun D l hi ↦ (a.len.pull l).vector fun F u hj ↦ ?_
  have f := ((hi.pull u).eqFin hj).iteQ (h.pull (u.trans l)) (Run.zeroQ F)
  exact (f.subQ (((y.pull l).line hi).pull u |>.entry hj)).congr fun i ↦ by
    simp only [residual,overQ,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul]
    split <;> simp

end GroupOptimization.GroupConstrainedIP.Intervals
