import GeneralDeltaIP.Paper2.TUMinor
import GeneralDeltaIP.SignFinish.Results

/-! # Uniform programs for the two greedy deletion passes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Matrix Polyhedra GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

namespace Minor

variable {Ω : Type} {src : Ω → Value} {r s N : Ω → ℕ}
    {D : ∀ i, Mat ℤ (r i) (s i)} {V : ∀ i, Finset (Fin (r i))}

private theorem rowsCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (width : Binary src (fun i ↦ .idx (s i)))
    (mat : Binary src (fun i ↦ .integerMatrix (D i))) (support : Binary src (fun i ↦ .mask (V i))) :
    Binary src (fun i ↦ .integerMatrix (rows (D i) (V i))) := by
  refine Binary.map seed (mat.pair (support.pair width)) fun _ h ↦ ?_
  refine h.fst.len.vec fun _ l a ↦ (h.snd.snd.pull l).vector fun G k b ↦ ?_
  have row := (h.fst.pull l).get (i := fun i ↦ i.2) a
  have active := (h.snd.fst.pull l).mem a
  refine ((active.pull k).ite ((row.pull k).entry b) (Run.zeroQ G)).congr fun i ↦ ?_
  simp only [rows,of_apply]
  split <;> simp [*]

theorem keepCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (width : Binary src (fun i ↦ .idx (s i)))
    (mat : Binary src (fun i ↦ .integerMatrix (D i))) :
    Binary src (fun i ↦ .mask (keep (D i))) := by
  let v := fun i k ↦ Value.mask (scan (D i) k)
  have count : Binary src (fun i ↦ .idx (r i)) := Binary.map seed mat fun _ h ↦ h.len
  have init : Binary src (fun i ↦ v i 0) :=
    Binary.map seed count fun _ h ↦ by simpa only [v,scan] using h.univ
  refine Binary.loop (v := v) count init ?_ ?_
  · have len := (indexBound count).pull (fun i : Steps r ↦ i.1)
    simp only [v,size,Value.mask_words,Value.mask_width,add_zero]
    exact (len.add len).add (.const 1)
  let arg := Binary.arg (fun i : Steps r ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) (v i.1 i.2.val))
  have unit := arg.fst.seq (seed.pull Sigma.fst)
  have data := arg.fst.seq (mat.pull Sigma.fst)
  have cols := arg.fst.seq (width.pull Sigma.fst)
  let small := fun i : Steps r ↦ (scan (D i.1) i.2.val).erase i.2
  have del : Binary _ (fun i ↦ .mask (small i)) :=
    Binary.map unit arg.snd fun _ h ↦ h.snd.erase (i := fun i ↦ i.2) h.fst
  have reduced := rowsCode unit cols data del
  have test := SignTable.testTU cols reduced
  refine (Binary.map unit (test.pair (arg.snd.snd.pair del)) fun _ h ↦
    h.fst.ite h.snd.fst h.snd.snd).congr fun i ↦ ?_
  simp only [v,scan,dite_eq_left i.2.isLt,small]
  split <;> rfl

private theorem answerCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (width : Binary src (fun i ↦ .idx (s i))) (mat : Binary src (fun i ↦ .integerMatrix (D i))) :
    Binary src (fun i ↦ answer (D i)) := by
  have first := keepCode seed width mat
  have rows := rowsCode seed width mat first
  have ht : Binary src (fun i ↦ .integerMatrix (other (D i))) :=
    Binary.map seed (rows.pair width) fun _ h ↦ Intervals.transposeCode h.fst h.snd
  have count : Binary src (fun i ↦ .idx (r i)) := Binary.map seed mat fun _ h ↦ h.len
  exact (SignTable.testTU width mat).pair (first.pair (keepCode seed count ht))

private theorem launch (time : Time N (fun i ↦ size (src i)))
    (seed : Binary src (fun _ ↦ Seed.seed true)) (width : Binary src (fun i ↦ .idx (s i)))
    (mat : Binary src (fun i ↦ .integerMatrix (D i))) :
    ∃ q d e, ∀ i, Runs q d e (N i) (src i) (verdict (D i)) := by
  have words : Time N (fun i ↦ (src i).words) := time.mono fun _ ↦ Nat.le_add_right ..
  have program : Certificates.Act (Certificates.make N src words) (fun i ↦ answer (D i)) :=
    (answerCode seed width mat).rescale time
  exact Certificates.Act.finish program (fun i ↦ certificate (D i))

private theorem inputTime {X : Ω → Value} (h : Time N (fun i ↦ size (X i))) (cols : Time N s) :
    Time N (fun i ↦ size (.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx (s i)) (X i)))) := by
  have dim : Time N (fun i ↦ size (.idx (s i))) := (cols.add (.const 1)).add (.const 0)
  refine (((Small.const (size (.pair (.idx 1) (.rat 1)))).add
    ((dim.add h).add (.const 1))).add (.const 1)).mono fun i ↦ ?_
  exact (size_pair ..).trans (Nat.add_le_add_right (Nat.add_le_add_left (size_pair ..) _) _)

private structure Job where
  r : ℕ
  s : ℕ
  D : Mat ℤ r s
  tern : ∀ a b, Polyhedra.Ternary (D a b)

private structure WithRow where
  r : ℕ
  s : ℕ
  A : Mat ℤ r s
  v : Fin s → ℤ
  tu : TotallyUnimodular A
  tern : ∀ j, Polyhedra.Ternary (v j)

private theorem ternary_bound (x : ℤ) (h : Polyhedra.Ternary x) : |x| ≤ 1 := by
  rcases h with rfl|rfl|rfl <;> decide

private theorem standalone :
    ∃ q d e, ∀ i : Job, Runs q d e (i.r+i.s) (input i.D) (verdict i.D) := by
  let dim := fun i : Job ↦ i.r + i.s
  let src := fun i : Job ↦ input i.D
  have cols : Time dim Job.s := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have ht := SignTable.ternaryTime (B := Job.D) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
    cols (fun i a b ↦ ternary_bound _ (i.tern a b))
  have arg : Binary src src := Certificates.Act.arg _ rfl
  exact launch (src := src) (D := Job.D) (inputTime ht cols) arg.fst arg.snd.fst arg.snd.snd

private theorem attached :
    ∃ q d e, ∀ i : WithRow,
      Runs q d e (i.r+i.s+1) (rowInput i.A i.v) (verdict (SignTable.stack i.A i.v)) := by
  let dim := fun i : WithRow ↦ i.r+i.s+1
  let src := fun i : WithRow ↦ rowInput i.A i.v
  have cols : Time dim WithRow.s := Small.base.mono fun i ↦ by dsimp [dim]; omega
  have count : Time dim WithRow.r := Small.base.mono fun i ↦ by dsimp [dim]; omega
  have ht := SignTable.ternaryTime (B := WithRow.A) count cols
    (fun i a b ↦ (sign_iff_abs_le _).mp (i.tu.apply a b))
  have row : Time dim (fun i ↦ size (.integerVector i.v)) := by
    simp only [size,Value.integerVector,Value.rats_words]
    refine ((cols.add cols).add (.const 1)).add ((Small.const 3).mono fun i ↦ ?_)
    refine Value.rats_width fun j ↦ ?_
    rcases i.tern j with h|h|h <;> rw [h] <;> decide
  have data : Time dim (fun i ↦ size (.pair (.integerMatrix i.A) (.integerVector i.v))) :=
    ((ht.add row).add (.const 1)).mono fun _ ↦ size_pair ..
  have arg : Binary src src := Certificates.Act.arg _ rfl
  refine launch (src := src) (D := fun i ↦ SignTable.stack i.A i.v)
    (inputTime data cols) arg.fst arg.snd.fst ?_
  refine Binary.map arg.fst arg.snd.snd fun _ h ↦ (h.fst.prepend h.snd).congr fun i ↦ ?_
  refine congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.cases <;> rfl

end Minor

theorem tuWithMinor : TUWithMinor := by
  obtain ⟨q,d,e,h⟩ := Minor.standalone
  obtain ⟨p,a,b,k⟩ := Minor.attached
  exact ⟨⟨q,d,e,fun {_ _} D t ↦ h ⟨_,_,D,t⟩⟩,
    ⟨p,a,b,fun {_ _} A v tu t ↦ k ⟨_,_,A,v,tu,t⟩⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
