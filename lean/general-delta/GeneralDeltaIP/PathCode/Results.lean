import GeneralDeltaIP.PathCode.Positions
import GroupOptimization.Minimization.BatchProgram

/-! # Subdividing signed readings on the machine

Split the original row into its first nonzero coefficient and the
remaining coefficients. They are added when the two endpoints coincide.
The remaining columns record consecutive occurrences with opposite signs.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N n m : Ω → ℕ}
    {π : ∀ i, Fin (N i) → Fin (n i)} {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    {e : ∀ i, Fin (N i)}

private theorem frontCode {v : ∀ i, Fin (m i) → ℤ} {j : ∀ i, Fin (m i)}
    (row : SP E (fun i ↦ .integerVector (v i)))
    (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (front (v i) (j i))) := by
  have init := row.len.all (R := fun i k ↦ v i k ≠ 0 → j i ≤ k) ?_
  · refine (init.ite (row.entry col) (Run.zeroQ E)).congr fun i ↦ ?_
    unfold front
    split <;> simp
  intro F l k
  have nz := (((row.pull l).entry k).eqQ (Run.zeroQ F)).neg
  exact (nz.imp ((col.pull l).le k)).iff fun _ ↦ by simp

private theorem baseCode (mat : SP E (fun i ↦ raw (A i)))
    (index : SP E (fun i ↦ labels (π i))) (key : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .integerVector (base (π i) (A i) (e i))) := by
  have row := mat.snd.get (i := fun i ↦ π i (e i)) (index.get (i := e) key)
  have start := firstCode index key
  have stop := lastCode index key
  refine mat.fst.vector fun D l j ↦ ?_
  have val := (row.pull l).entry j
  have head := frontCode (row.pull l) j
  have left := (start.pull l).iteQ head (Run.zeroQ D)
  have right := (stop.pull l).iteQ (val.subQ head) (Run.zeroQ D)
  exact (left.addQ right).congr fun _ ↦ by simp [base]

private theorem linkCode (index : SP E (fun i ↦ labels (π i)))
    (key : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .integerVector (link (π i) (e i))) := by
  have slots := slotsCode index
  refine slots.len.vector fun D l j ↦ ?_
  have pos := (slots.pull l).get (i := fun i ↦ i.2) j
  have test := nextCode (e := fun i : Steps (fun i ↦ (bridges (π i)).card) ↦ slot (π i.1) i.2)
    (index.pull l) pos (key.pull l)
  have one := Run.oneQ D
  refine (((key.pull l).eqFin pos).ite one (test.ite one.negQ (Run.zeroQ D))).congr fun i ↦ ?_
  simp [link]
  split_ifs <;> rfl

theorem expandCode (mat : SP E (fun i ↦ raw (A i))) (index : SP E (fun i ↦ labels (π i))) :
    SP E (fun i ↦ raw (expand (π i) (A i))) := by
  refine (mat.fst.add (slotsCode index).len).both (Q := fun _ _ ↦ True) ?_
  refine index.len.vec fun D l j ↦ ?_
  exact Run.concat (E := D) (U := fun _ ↦ ℤ) (encode := fun _ a ↦ Value.rat a)
    (x := fun i ↦ base (π i.1) (A i.1) i.2) (y := fun i ↦ link (π i.1) i.2)
    (baseCode (mat.pull l) (index.pull l) j) (linkCode (index.pull l) j)

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path
