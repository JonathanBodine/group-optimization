import GeneralDeltaChallenges.ForestRepair
import GeneralDeltaIP.ForestCorrection.Results
import GeneralDeltaIP.ForestCutCode.Results

/-! # Voting on forest rows and testing candidate endpoint signs -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {K : ∀ i, Finset (Fin (m i))} {f : ∀ i, Fin (m i) → Fin (m i)}
    {s : ∀ i, Fin (m i) → ℚ} {x y : Ω → ℚ} {u v : ∀ i, Fin (m i)}
    {e : ∀ i, Fin (N i)}

private theorem chooseRowCode (data : Given E D) (rep : SP E (fun i ↦ Path.labels (f i))) :
    SP E (fun i ↦ .rats (chooseRow (D i).r (f i))) := by
  refine rep.len.vector fun F l t ↦ ?_
  have ft := (rep.pull l).get (i := fun i ↦ i.2) t
  have a (j) := ((data.r j).pull l).entry t |>.mulQ (((data.r j).pull l).entry ft)
  have sum := ((a 0).addQ (a 1)).addQ (a 2)
  have prod := ((a 0).mulQ (a 1)).mulQ (a 2)
  have two : SP F (fun _ ↦ .rat 2) :=
    ((Run.oneQ F).addQ (Run.oneQ F)).congr fun _ ↦ by norm_num
  exact (sum.subQ prod).divQ two (fun _ ↦ by norm_num)

private theorem termCode (tree : Known E T) (row : SP E (fun i ↦ .rats (s i)))
    (vertex : SP E (fun i ↦ .idx (u i).val)) (a : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .rats (term (s i) ((T i).P (u i)) (x i))) := by
  have path := tree.paths.get (i := u) vertex
  refine path.len.vector fun F l j ↦ ?_
  have num := ((row.pull l).entry j).mulQ (a.pull l)
  refine (((path.pull l).mem j).ite num (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ (T i.1).P (u i.1) <;> simp [term,mark,h]

private theorem columnCode (tree : Known E T) (row : SP E (fun i ↦ .rats (s i)))
    (left : SP E (fun i ↦ .idx (u i).val)) (right : SP E (fun i ↦ .idx (v i).val))
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .rat (y i))) :
    SP E (fun i ↦ .rats (column (T i) (s i) (u i) (v i) (x i) (y i))) := by
  have p := termCode tree row left a
  have q := termCode tree row right b
  exact row.len.vector fun _ l j ↦ ((p.pull l).entry j).addQ ((q.pull l).entry j)

private theorem passesCode (tree : Known E T) (data : Given E D)
    (mask : SP E (fun i ↦ .mask (K i))) (row : SP E (fun i ↦ .rats (s i)))
    (edge : SP E (fun i ↦ .idx (e i).val))
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .rat (y i))) :
    SP E (fun i ↦ .bit (decide (passes (D i) (T i) (K i) (s i) (e i) (x i) (y i)))) := by
  have left := data.u.get (i := e) edge
  have right := data.v.get (i := e) edge
  have cand := columnCode tree row left right a b
  have hit := allView (E := E) (fun i j ↦ (D i).R (e i) j →
    column (T i) (s i) ((D i).u (e i)) ((D i).v (e i)) (x i) (y i) -
    column (T i) ((D i).r j) ((D i).u (e i)) ((D i).v (e i))
      ((D i).x (e i) j) ((D i).y (e i) j) ∈
      correction (T i) (K i) (s i) ⊔ correction (T i) (K i) ((D i).r j)) ?_
  · exact hit.iff fun _ ↦ Iff.rfl
  intro j
  have old := columnCode tree (data.r j) left right ((data.x j).entry edge) ((data.y j).entry edge)
  refine ((givenMem data edge j).imp (Q := fun _ _ ↦ True) ?_).iff fun _ ↦ Iff.rfl
  refine correctionCode tree mask row (data.r j) ?_
  exact row.len.vector fun _ l t ↦ ((cand.pull l).entry t).subQ ((old.pull l).entry t)

private theorem trySignsCode (tree : Known E T) (data : Given E D)
    (mask : SP E (fun i ↦ .mask (K i))) (row : SP E (fun i ↦ .rats (s i)))
    (edge : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ let p := trySigns (passes (D i) (T i) (K i) (s i) (e i))
      Value.pair (.rat p.1) (.rat p.2)) := by
  have pos := Run.oneQ E
  have neg := pos.negQ
  have pp := passesCode tree data mask row edge pos pos
  have pn := passesCode tree data mask row edge pos neg
  have np := passesCode tree data mask row edge neg pos
  refine (pp.ite (pos.both pos) (pn.ite (pos.both neg)
    (np.ite (neg.both pos) (neg.both neg)))).congr fun i ↦ ?_
  simp only [trySigns]
  split_ifs <;> rfl

theorem repairCode : RepairCode := by
  intro Ω E N m T D K f tree data mask rep
  have row := chooseRowCode data rep
  have pairs : SP E (fun i ↦ Value.vec (N i) fun e ↦
      let q := repair (D i) (T i) (K i) (f i)
      Value.pair (.rat (q.x e)) (.rat (q.y e))) := by
    refine data.u.len.vec fun F l e ↦ ?_
    have forest : Known F (fun i ↦ T i.1) :=
      ⟨tree.up.pull l,tree.ht.pull l,tree.paths.pull l,tree.liveMask.pull l⟩
    have rows : Given F (fun i ↦ D i.1) :=
      ⟨data.u.pull l,data.v.pull l,fun j ↦ (data.dom j).pull l,fun j ↦ (data.r j).pull l,
        fun j ↦ (data.x j).pull l,fun j ↦ (data.y j).pull l⟩
    exact trySignsCode forest rows (mask.pull l) (row.pull l) e
  unfold Form.output
  refine row.both (Q := fun _ _ ↦ True) ?_
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact pairs.len.vector fun _ l e ↦ ((pairs.pull l).get (i := fun i ↦ i.2) e).fst
  exact pairs.len.vector fun _ l e ↦ ((pairs.pull l).get (i := fun i ↦ i.2) e).snd

end GroupOptimization.GeneralDeltaIP.ForestCode
