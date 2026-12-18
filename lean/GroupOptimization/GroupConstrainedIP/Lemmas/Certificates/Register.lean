import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Answer
import GroupOptimization.RAM.Gram
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP
open scoped Classical

universe v
variable {Ω : Type v} {E : Env Ω} {p n m k : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {b : ∀ u, Vec ℤ (p u)} {c : ∀ u, Vec ℤ (n u)}
  {x : ∀ u, Vec ℚ (n u)} {solve : LPSolver}

theorem stackProgram {C : ∀ u, Mat ℤ (m u) (n u)}
    (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hc : SP E (fun u ↦ .integerMatrix (C u))) :
    SP E (fun u ↦ .integerMatrix (stack (A u) (C u))) :=
  Run.concat (U := fun u ↦ Vec ℤ (n u)) (encode := fun _ ↦ Value.integerVector)
    (x := fun u ↦ A u) (y := fun u ↦ C u) ha hc

theorem appendProgram {d : ∀ u, Vec ℤ (m u)} (hb : SP E (fun u ↦ .integerVector (b u)))
    (hd : SP E (fun u ↦ .integerVector (d u))) :
    SP E (fun u ↦ .integerVector (Fin.append (b u) (d u))) :=
  Run.concat (U := fun _ ↦ ℤ) (encode := fun _ v ↦ .rat v) (x := b) (y := d) hb hd

theorem zeroProgram (h : SP E (fun u ↦ .idx (p u))) :
    SP E (fun u ↦ .integerVector (0 : Vec ℤ (p u))) :=
  h.zeroHeights

theorem negProgram (h : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .integerVector (-b u)) := by
  refine h.len.vector fun D l hi ↦ ?_
  exact ((h.pull l).entry hi).negQ.congr fun _ ↦ by simp

theorem minus (h : SP E (fun u ↦ .integerMatrix (A u))) :
    SP E (fun u ↦ .integerMatrix (-A u)) := by
  refine h.len.vec fun D l hi ↦ ?_
  exact negProgram (b := fun i : Steps p ↦ A i.1 i.2) ((h.pull l).get (i := fun i ↦ i.2) hi)

theorem dualProgram (ha : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .integerMatrix (dual (A u))) := by
  have a : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have tr : SP E (fun u ↦ .integerMatrix (A u)ᵀ) :=
    hn.vec fun _ l hi ↦ (a.pull l).matrixColumn hi
  have one : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (p u) (p u))) :=
    a.len.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (p u) (p u)) by
      ext; simp [overQ,Matrix.one_apply])
  exact stackProgram (minus one) (stackProgram tr (minus tr))

theorem weightProgram (ha : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .rat (weight (A u))) := by
  have a : SP E (fun u ↦ .mat (overQ (A u))) := ha
  exact (a.gramMatrix hn).determinant.congr fun u ↦ by rw [castWeight]

theorem activeProgram (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .integerMatrix (active (A u) (b u) (x u))) := by
  have a : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have f := a.mulVec hx
  refine ha.len.vec fun D l hi ↦ ?_
  have e := ((f.pull l).entry hi).eqQ ((hb.pull l).entry hi)
  exact (e.ite ((a.pull l).line hi) ((zeroProgram hx.len).pull l)).congr fun i ↦ by
    change _ = Value.integerVector (if (overQ (A i.1) *ᵥ x i.1) i.2 = b i.1 i.2 then A i.1 i.2 else 0)
    split <;> rfl

theorem displayProgram (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hx : SP E (fun u ↦ .rats (x u)))
    (hk : SP E (fun u ↦ .rat (k u))) :
    SP E (fun u ↦ display (A u) (b u) (x u) (k u)) := by
  have h := weightProgram (activeProgram ha hb hx) hx.len
  have d : SP E (fun u ↦ .rat ((weight (active (A u) (b u) (x u)) : ℚ)^2)) :=
    (h.mulQ h).congr fun _ ↦ by rw [pow_two]
  exact (hx.len.vector fun _ l hi ↦ (d.pull l).mulQ ((hx.pull l).entry hi)).both
    (hx.len.vector fun _ l _ ↦ (d.mulQ hk).pull l)

theorem extendProgram (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .integerMatrix (extend (A u) (x u))) := by
  have w := (weightProgram ha hx.len).eqQ (.zeroQ E)
  apply stackProgram ha
  refine hx.len.vec fun D l hi ↦ (hx.len.pull l).vector fun F r hj ↦ ?_
  have h := ((hx.pull l).entry hi).leQ (.zeroQ D)
  have z := ((h.ite (.oneQ D) (Run.oneQ D).negQ).pull r)
  exact (((hi.pull r).eqFin hj).ite (((w.pull l).pull r).ite z (.zeroQ F))
    (.zeroQ F)).congr fun i ↦ by
      simp [diagonal,signs,apply_ite Value.rat]

end GroupOptimization.GroupConstrainedIP.Certificates
