import GeneralDeltaIP.Paper4.Search

/-! # Detecting an incident wing in need of removal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Binary DisplayTree BinaryCode RecoverRegular
open scoped Classical

open private cleanCode pinCode pinFrom changeInst from GeneralDeltaIP.DisplayPivot.Results

section

variable {n m k : ℕ}

def marks (A : Tree n m k) (u : Fin m) (L : Rational n) (W : DisplayTree.Space n) :=
  Value.vec k fun j ↦ flags L W (A.away u j)

def trouble (A : Tree n m k) (u : Fin m) (L : Rational n) (W : DisplayTree.Space n) (j : Fin k) :=
  A.meets u j ∧ ¬ clean L W (↑(A.away u j))

theorem choose_pin {L : Rational n} {W : DisplayTree.Space n} {X : Finset (Fin n)}
    (no : ¬ clean L W (↑X)) : bad L W X (pinFrom L W (↑X)) := by
  cases e : pinFrom L W (↑X)
  · unfold pinFrom at e
    exact fun good ↦ no ⟨changeInst.mp (not_not.mp (of_decide_eq_false e)),changeInst.mp good⟩
  unfold pinFrom at e
  exact fun good ↦ of_decide_eq_true e (changeInst.mp good)

end

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a m k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)} {j : ∀ i, Fin (k i)}
    {L : ∀ i, Rational (n i)} {W : ∀ i, DisplayTree.Space (n i)}

theorem awayCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (tree : Binary src (fun i ↦ (A i).encode))
    (idx : Binary src (fun i ↦ .idx (u i).val))
    (edge : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ .mask ((A i).away (u i) (j i))) := by
  refine Binary.map seed (tree.pair (idx.pair edge)) fun F t ↦ ?_
  have entry := t.fst.snd.get (i := j) t.snd.snd
  have side := entry.snd.snd
  have other : SP F (fun i ↦ .mask ((A i).side (j i))ᶜ) :=
    side.len.mask fun _ l j ↦ ((side.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  refine ((entry.fst.eq t.snd.fst).ite side other).congr fun i ↦ ?_
  by_cases h : (A i).T.parent (j i) = u i
  · simp [Tree.away,h]
  simp [Tree.away,h,← Fin.ext_iff]

theorem marksCode (D : ℕ) (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (B i))) (tree : Binary src (fun i ↦ (A i).encode))
    (idx : Binary src (fun i ↦ .idx (u i).val))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) :
    Binary src (fun i ↦ marks (A i) (u i) (Cap.rowSpace (H i)) (space (B i))) := by
  have len : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst tree fun _ t ↦ t.snd.len
  unfold marks
  refine Binary.tab len ?_
  let d := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have mat := d.fst.seq (arg.pull Sigma.fst)
  have cmp := d.fst.seq (bin.pull Sigma.fst)
  have enc := d.fst.seq (tree.pull Sigma.fst)
  have ctr := d.fst.seq (idx.pull Sigma.fst)
  have mask := awayCode (Ω := Steps k) (A := fun i ↦ A i.1)
    (u := fun i ↦ u i.1) (j := fun i ↦ i.2) mat.fst enc ctr d.snd
  exact bitData_iff.mp (flagsCode D (Ω := Steps k) (H := fun i ↦ H i.1)
    (A := fun i ↦ B i.1) (X := fun i ↦ (A i.1).away (u i.1) i.2)
    (bitData_iff.mpr mat) (bitData_iff.mpr cmp) (bitData_iff.mpr mask) (fun i ↦ cap i.1))

private theorem troubleAt (tree : SP E (fun i ↦ (A i).encode))
    (idx : SP E (fun i ↦ .idx (u i).val))
    (data : SP E (fun i ↦ marks (A i) (u i) (L i) (W i)))
    (edge : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (trouble (A i) (u i) (L i) (W i) (j i)))) := by
  have entry := tree.snd.get (i := j) edge
  have meet := (entry.fst.eq idx).disj (entry.snd.fst.eq idx)
  have ok := cleanCode (L := L) (W := W) (X := fun i ↦ (A i).away (u i) (j i))
    (data.get (i := j) edge)
  exact (meet.conj ok.neg).iff fun _ ↦ by simp [trouble,Tree.meets,Fin.ext_iff]

theorem troubleCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (tree : Binary src (fun i ↦ (A i).encode))
    (idx : Binary src (fun i ↦ .idx (u i).val))
    (data : Binary src (fun i ↦ marks (A i) (u i) (L i) (W i))) :
    Binary src (fun i ↦ .bit (decide (∃ l, trouble (A i) (u i) (L i) (W i) l))) := by
  refine Binary.map seed (tree.pair (idx.pair data)) fun _ t ↦ ?_
  refine (t.snd.snd.len.any (R := fun i ↦ trouble (A i) (u i) (L i) (W i)) ?_).iff fun _ ↦ Iff.rfl
  intro _ l edge
  exact troubleAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
    (A := fun i ↦ A i.1) (u := fun i ↦ u i.1) (j := fun i ↦ i.2)
    (t.fst.pull l) (t.snd.fst.pull l) (t.snd.snd.pull l) edge

theorem chooseWing (seed : Binary src (fun _ ↦ Seed.seed true))
    (tree : Binary src (fun i ↦ (A i).encode))
    (idx : Binary src (fun i ↦ .idx (u i).val))
    (data : Binary src (fun i ↦ marks (A i) (u i) (L i) (W i)))
    (ex : ∀ i, ∃ l, trouble (A i) (u i) (L i) (W i) l) :
    ∃ (j : ∀ i, Fin (k i)) (p : Ω → Bool), Binary src (fun i ↦ .idx (j i).val) ∧
      Binary src (fun i ↦ .bit (p i)) ∧ (∀ i, (A i).meets (u i) (j i)) ∧
      ∀ i, bad (L i) (W i) ((A i).away (u i) (j i)) (p i) := by
  let j := fun i ↦ Machine.pick (ex i)
  have edge : Binary src (fun i ↦ .idx (j i).val) := by
    refine Binary.map seed (tree.pair (idx.pair data)) fun _ t ↦ t.snd.snd.len.selectIndex
      (R := fun i ↦ trouble (A i) (u i) (L i) (W i)) ex ?_
    intro _ l a
    exact troubleAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
      (A := fun i ↦ A i.1) (u := fun i ↦ u i.1) (j := fun i ↦ i.2)
      (t.fst.pull l) (t.snd.fst.pull l) (t.snd.snd.pull l) a
  let X := fun i ↦ (A i).away (u i) (j i)
  refine ⟨j,fun i ↦ pinFrom (L i) (W i) (↑(X i)),edge,?_,
    fun i ↦ (Machine.pick_spec (ex i)).1,fun i ↦ choose_pin (Machine.pick_spec (ex i)).2⟩
  exact Binary.map seed (data.pair edge) fun _ t ↦ pinCode (L := L) (W := W) (X := X)
    (t.fst.get (i := j) t.snd)

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
