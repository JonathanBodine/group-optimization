import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.ProjectionCode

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

theorem rows (h : SP E (fun i ↦ .vec (r i) fun j ↦ .fractions (V i j))) :
    SP E (fun i ↦ .integerMatrix (clearRows (V i))) :=
  h.len.vec fun _ l hj ↦ clearProgram (v := fun i : Steps r ↦ V i.1 i.2)
    ((h.pull l).get (i := fun i ↦ i.2) hj)

theorem rowCode (hv : SP E (fun i ↦ .vec (r i) fun j ↦ .fractions (V i j)))
    (hb : SP E (fun i ↦ .fractions (C i))) :
    SP E (fun i ↦ .integerMatrix (eqMatrix (V i) (C i))) ∧
    SP E (fun i ↦ .integerVector (eqTarget (V i) (C i))) := by
  refine ⟨scale (rows hv) ((factors hb).congr fun _ ↦ by simp),?_⟩
  refine hv.len.vector fun D l hj ↦ ?_
  have f := factors (v := fun i : Steps r ↦ V i.1 i.2) ((hv.pull l).get (i := fun i ↦ i.2) hj)
  exact (f.mulQ (((clearProgram hb).pull l).entry hj)).congr fun _ ↦ by simp [eqTarget]

theorem projected (ha : SP E (fun i ↦ .integerMatrix (X i)))
    (hb : SP E (fun i ↦ .fractions (W i))) :
    SP E (fun i ↦ .integerMatrix ((factor (W i) : ℤ) • X i)) ∧
    SP E (fun i ↦ .integerVector (X i *ᵥ clearVec (W i))) := by
  have g : SP E (fun i ↦ .mat (overQ (X i))) := ha
  refine ⟨scale ha ((factors hb).congr fun _ ↦ by simp),?_⟩
  have e (i) : Value.integerVector (X i *ᵥ clearVec (W i)) =
      .rats (overQ (X i) *ᵥ intVec ℚ (clearVec (W i))) :=
    congrArg Value.rats (castVec (X i) (clearVec (W i)))
  simp only [e]
  exact g.mulVec (x := fun i ↦ intVec ℚ (clearVec (W i))) (clearProgram hb)

theorem transposeCode (ha : SP E (fun i ↦ .integerMatrix (M i))) (hk : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .integerMatrix (M i)ᵀ) := by
  have a : SP E (fun i ↦ .mat (overQ (M i))) := ha
  exact hk.vec fun _ l hj ↦ (a.pull l).matrixColumn hj

theorem pointCode (hv : SP E (fun i ↦ .vec (r i) fun j ↦ .fractions (V i j)))
    (hb : SP E (fun i ↦ .fractions (W i))) :
    SP E (fun i ↦ .integerMatrix (pointMatrix (V i) (W i))) ∧
    SP E (fun i ↦ .integerVector (pointTarget (V i) (W i))) := by
  unfold pointMatrix pointTarget
  exact projected (projection (transposeCode (rows hv) hb.fst.len) hv.len) hb

theorem limitCode (hl : SP E (fun i ↦ .ends (L i))) :
    SP E (fun i ↦ .integerMatrix (limits (L i))) ∧ SP E (fun i ↦ .integerVector (ends (L i))) := by
  refine ⟨?_,hl.len.vector fun _ l hj ↦ ((hl.pull l).get (i := fun i ↦ i.2) hj).snd⟩
  refine hl.len.vec fun D l hi ↦ (hl.len.pull l).vector fun T p hj ↦ ?_
  have h := ((hl.pull l).get (i := fun i ↦ i.2) hi).fst.holds
  exact (((hi.pull p).eqFin hj).ite ((h.pull p).ite (.oneQ T) (Run.zeroQ T))
    (.zeroQ T)).congr fun i ↦ by simp [limits,diagonal,apply_ite Value.rat]

theorem systemCode (ha : SP E (fun i ↦ .integerMatrix (M i)))
    (hb : SP E (fun i ↦ .integerVector (B i))) (hl : SP E (fun i ↦ .ends (L i)))
    (hu : SP E (fun i ↦ .ends (U i))) :
    SP E (fun i ↦ .integerMatrix (system (M i) (L i) (U i))) ∧
    SP E (fun i ↦ .integerVector (rhs (B i) (L i) (U i))) :=
  ⟨stackProgram (stackProgram ha (minus ha))
    (stackProgram (minus (limitCode hl).1) (limitCode hu).1),
    appendProgram (appendProgram hb (negProgram hb))
      (appendProgram (negProgram (limitCode hl).2) (limitCode hu).2)⟩

end GroupOptimization.GroupConstrainedIP.Intervals
