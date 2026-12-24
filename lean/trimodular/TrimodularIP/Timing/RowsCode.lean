import TrimodularIP.Timing.Ordered

/-!
Writing the two kinds of rows of the split matrix.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {m n r : Ω → ℕ}
  {M : ∀ u, Mat ℤ (m u) (n u)} {p : ∀ u, Fin (r u) → Fin (m u)}
  {S : ∀ u, Strip (Fin (m u)) (n u)} {w : ∀ u, Vec ℤ (n u)}

theorem mainCode
    (hm : SP E (fun i ↦ .integerMatrix (M i)))
    (hp : SP E (fun i ↦ .indices fun j ↦ (p i j).val)) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .integerVector (mainRows (M i) (p i) j)) := by
  refine hm.len.vec fun _ l hi ↦ ?_
  refine appendProgram ((hm.pull l).get (i := fun j ↦ j.2) hi) ?_
  refine (hp.len.pull l).vector fun D t hj ↦ ?_
  have k := (hp.pull (t.trans l)).get (i := fun j ↦ j.2) hj
  refine ((k.eqFin (hi.pull t)).iteQ (Run.literalInt D (-1)) (.zeroQ D)).congr fun j ↦ ?_
  simp

theorem privateCode (hn : SP E (fun i ↦ .idx (n i))) (hr : SP E (fun i ↦ .idx (r i))) :
    SP E (fun i ↦ .vec (r i) fun j ↦ .integerVector (privateRows (n i) j)) := by
  refine hr.vec fun _ l hi ↦ ?_
  refine appendProgram (hn.zeroHeights.pull l) ?_
  refine (hr.pull l).vector fun D t hj ↦ ?_
  exact ((hj.eqFin (hi.pull t)).iteQ (Run.oneQ D) (.zeroQ D)).congr fun _ ↦ by simp

theorem matrixCode
    (hm : SP E (fun i ↦ .integerMatrix (S i).M))
    (hn : SP E (fun i ↦ .idx (n i)))
    (hp : SP E (fun i ↦ .indices fun j ↦ (p i j).val)) :
    SP E (fun i ↦ .integerMatrix (ordered (S i) (p i)).Q) := by
  simp only [ordered_matrix]
  exact Run.concat (U := fun i ↦ Vec ℤ (n i + r i)) (encode := fun _ ↦ Value.integerVector)
    (x := fun i ↦ mainRows (S i).M (p i)) (y := fun i ↦ privateRows (r := r i) (n i))
    (mainCode hm hp) (privateCode hn hp.len)

theorem maskCode
    (hk : SP E (fun i ↦ .indices (S i).k))
    (hp : SP E (fun i ↦ .indices fun j ↦ (p i j).val)) :
    SP E (fun i ↦ .vec (m i+r i) fun j ↦ .bit (decide (j ∈ (ordered (S i) (p i)).fixed))) := by
  have hv : SP E (fun i ↦ .vec (m i) fun j ↦ .bit (decide ((S i).k j = 0))) :=
    hk.len.vec fun D l hi ↦ ((hk.pull l).get (i := fun j ↦ j.2) hi).eq (.zero D)
  have hn : SP E (fun i ↦ .vec (r i) fun _ ↦ .bit false) :=
    hp.len.vec fun D _ _ ↦ Run.no D
  refine (Run.concat (U := fun _ ↦ Bool) (encode := fun _ ↦ Value.bit)
    (x := fun i j ↦ decide ((S i).k j = 0)) (y := fun i (_ : Fin (r i)) ↦ false)
    hv hn).congr fun i ↦ ?_
  exact congrArg (fun f ↦ Value.vec _ fun j ↦ .bit (f j)) (ordered_fixed (S i) (p i)).symm

theorem encodeCode
    (hm : SP E (fun i ↦ .integerMatrix (S i).M))
    (hl : SP E (fun i ↦ .integerVector (S i).l))
    (hk : SP E (fun i ↦ .indices (S i).k))
    (hp : SP E (fun i ↦ .indices fun j ↦ (p i j).val))
    (hw : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ (ordered (S i) (p i)).encoded (Strip.pad (r i) (w i))) := by
  have ha : SP E (fun i ↦ .integerVector (ordered (S i) (p i)).a) := by
    simp only [ordered_offset]
    exact appendProgram (negProgram hl) hp.len.zeroHeights
  have hc : SP E (fun i ↦ .integerVector (Strip.pad (r i) (w i))) :=
    appendProgram hw hp.len.zeroHeights
  exact (matrixCode (S := S) hm hw.len hp).both (ha.both ((maskCode (S := S) hk hp).both hc))

end GroupOptimization.TrimodularIP.Short.Translation
