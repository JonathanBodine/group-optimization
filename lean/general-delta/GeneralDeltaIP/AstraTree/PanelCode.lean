import GeneralDeltaIP.AstraTree.Query
import GeneralDeltaIP.AstraTree.Merge

/-! # Computing the readings and all the labelled fiber queries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {M : ∀ i, (U i).Side}
  {x y : ∀ i, (U i).X} {X Y Z : ∀ i, (U i).Table} {P : ∀ i, (U i).Pool}

variable {D k g : ℕ} {W m : Ω → ℕ} {F : ∀ i, (U i).Panel (M i) D}
  {R : ∀ i, Mat ℤ (m i) (U i).N}

theorem hCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ .mask (M i))) :
    SP E (fun i ↦ Chart.input false ((U i).H (M i))) := by
  have t := (eqnsCode (I := fun i ↦ (U i).I) a).snd.fst
  have n := a.snd.snd.snd.fst.fst.len
  have m := maskCode h t.len (t.transposed n)
  exact a.fst.both (n.both ((Run.no E).both (m.transposed t.len)))

theorem readingCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ .mask (M i)))
    (b : SP E (fun i ↦ .integerMatrix (R i)))
    (p : ∀ i, Cap.Presents (R i) (Cap.rowSpace ((U i).H (M i)))) (z : ∀ i, small (R i) D) :
    SP E (fun i ↦ .integerMatrix (panel (p i) (z i)).A) := by
  have m := RawBox.convertCode (U := fun i ↦ (U i).face (M i)) (faceCode (U := U) a h)
  have r := rankCode (I := fun i ↦ (U i).face (M i)) (faceCode (U := U) a h)
  have t := b.matrixMul m r
  exact b.pickRows (t.greedyOrder t.len.empty fun i ↦ rank_read (detects_basis (p i)) ((U i).face_span _))

theorem build (a : Act E (fun i ↦ (U i).I.input)) (h : Act E (fun i ↦ .mask (M i)))
    (pos : 1 ≤ D) (hp : ∀ i, (U i).Leaf (M i) D k) :
    ∃ F : ∀ i, (U i).Panel (M i) D, Act E (fun i ↦ .integerMatrix (F i).A) := by
  have s := mapAct a.fst (a.pair h) fun V t ↦ hCode (U := U) t.fst t.snd
  obtain ⟨q,d,e,solve⟩ := Chart.smallBases D pos
  have time : Time E.N (fun i ↦ (U i).N + ((U i).I.n-(U i).I.convert.r)) :=
    (indexBound h.len).add (indexBound s.snd.snd.snd.len)
  obtain ⟨u,o,ok⟩ := subroutine s time (fun i ↦ solve _ _ (h_small (hp i)))
  choose m l A Q eq p ker sz sm using ok
  have b : Act E (fun i ↦ .integerMatrix (A i)) := (actCongr o eq).fst
  exact ⟨fun i ↦ panel (p i) (sz i),mapAct a.fst (a.pair (h.pair b)) fun V t ↦
    readingCode (U := U) t.fst t.snd.fst t.snd.snd p sz⟩

theorem lowerCode (h : SP E (fun i ↦ .integerMatrix (R i)))
    (l : SP E (fun i ↦ .integerVector (x i))) (u : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (lower (R i) (x i) (y i))) := by
  refine h.len.vector fun _ r j ↦ ?_
  have row := (h.pull r).line j
  simp only [lower, Int.cast_sum]
  refine (l.len.pull r).sumQ fun V s t ↦ ?_
  have c := (row.pull s).entry t
  have v := ((l.pull r).pull s).entry t
  have w := ((u.pull r).pull s).entry t
  exact ((c.mulQ v).minQ (c.mulQ w)).congr fun i ↦ by simp

theorem alphabetCode (D : ℕ) (n : SP E (fun i ↦ .idx (U i).N))
    (w : SP E (fun i ↦ .idx (W i))) :
    SP E (fun i ↦ .idx (alphabet (U i).N D (W i))) :=
  (Run.one E).add ((n.mul (Run.const E D)).mul w)

theorem trialsCode (D k : ℕ) (a : SP E (fun i ↦ (U i).I.input))
    (w : SP E (fun i ↦ .idx (W i))) :
    SP E (fun i ↦ .idx (Panel.trials (U i) D k (W i))) :=
  (power k (alphabetCode (U := U) D a.snd.snd.snd.fst.fst.len w)).mul a.snd.fst.fst.len

theorem endsCode (z : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .ends (fun j ↦ some (x i j))) := by
  refine z.len.vec fun V r j ↦ ?_
  exact ((Run.yes V).both ((z.pull r).entry j)).congr fun i ↦ rfl

theorem indexCode (a : SP E (fun i ↦ (U i).I.input))
    (w : SP E (fun i ↦ .idx (W i))) {j : ∀ i, Panel.Index (U i) D k (W i)}
    (r : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .element (U i).I.L.e (Panel.target (j i))) := by
  have p := power k (alphabetCode (U := U) D a.snd.snd.snd.fst.fst.len w)
  exact (a.snd.fst.fst.len.unpackVertex (j := j) p r).congr fun i ↦ by simp [Panel.target,Value.element]

theorem queryCode (a : SP E (fun i ↦ (U i).src)) (h : SP E (fun i ↦ .mask (M i)))
    (hp : ∀ i, (U i).Leaf (M i) D k) (f : SP E (fun i ↦ .integerMatrix (F i).A))
    (w : SP E (fun i ↦ .idx (W i))) {j : ∀ i, Panel.Index (U i) D k (W i)}
    (r : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ ((F i).query (hp i) (j i)).input) := by
  have q := eqnsCode (I := fun i ↦ (U i).face (M i)) (faceCode (U := U) a.fst h)
  have z := indexCode (U := U) (j := j) a.fst w r
  have s := alphabetCode (U := U) D h.len w
  have key := (power k s).gridRow (a.fst.snd.fst.fst.len) r
  have read := prefixCode k (fun i ↦ (hp i).2) f.len s
    (j := fun i ↦ (finProdFinEquiv.symm (j i)).1) key
  have l := padCode h a.snd.fst
  have u := padCode h a.snd.snd
  have lower := lowerCode (U := U) f l u
  have b := appendProgram q.snd.snd.fst (lower.addHeights read)
  have lab := a.fst.snd.fst
  exact (lab.fst.both (lab.snd.fst.both z)).both
    ((stackProgram q.snd.fst f).both (b.both ((endsCode (U := U) l).both
      ((endsCode (U := U) u).both q.snd.snd.snd.snd.snd))))

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
