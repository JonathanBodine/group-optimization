import GeneralDeltaIP.Paper4.Update
import GeneralDeltaIP.DisplayPivot.Results

/-! # Choosing an edge for cap descent or locating a center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Binary DisplayTree BinaryCode RecoverRegular
open scoped Classical

section

variable {n m k : ℕ}

def unit (L : Rational n) (X : Finset (Fin n)) := Cap.rho (sectionSpace L (↑X)) = 1

def tests (A : Tree n m k) (L : Rational n) :=
  Value.vec k fun j ↦ .pair (.bit (decide (unit L (A.side j))))
    (.bit (decide (unit L (A.side j)ᶜ)))

private theorem incident (A : Tree n m k) (L : Rational n) (u : Fin m) (j : Fin k) :
    ((¬ A.T.parent j = u ∨ unit L (A.side j)) ∧
      (¬ A.T.child j = u ∨ unit L (A.side j)ᶜ)) ↔
      (A.meets u j → unit L (A.away u j)) := by
  constructor
  · rintro ⟨a,d⟩ (rfl|rfl)
    · rw [Tree.from_parent]
      exact a.resolve_left (not_not.mpr rfl)
    rw [Tree.from_child]
    exact d.resolve_left (not_not.mpr rfl)
  intro ok
  refine ⟨or_iff_not_imp_left.mpr fun h ↦ ?_,or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  · rw [← not_not.mp h] at ok
    rw [← Tree.from_parent]
    exact ok (.inl rfl)
  rw [← not_not.mp h] at ok
  rw [← Tree.from_child]
  exact ok (.inr rfl)

end

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a m k : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    {A : ∀ i, Tree (n i) (m i) (k i)} {u : ∀ i, Fin (m i)} {j : ∀ i, Fin (k i)}
    {L : ∀ i, Rational (n i)} {W : ∀ i, DisplayTree.Space (n i)}

private theorem unitCodeAt {X : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ capSource (H i))) (mask : Binary src (fun i ↦ .mask (X i))) :
    Binary src (fun i ↦ .bit (decide (unit (Cap.rowSpace (H i)) (X i)))) := by
  have input : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin (X i).card) ℤ),
        y = OddPivot.input M ∧ Cap.rowSpace M = segment (Cap.rowSpace (H i)) (X i) true) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair mask) fun _ data ↦ ?_
    obtain ⟨d,M,m,em⟩ := rationalSegment true (H := H) (X := X) data.fst data.snd
    exact ⟨_,m,fun i ↦ ⟨_,M i,rfl,em i⟩⟩
  obtain ⟨_,code,ok⟩ := input
  choose d M eq em using ok
  have data : Binary src (fun i ↦ OddPivot.input (M i)) := actCongr code eq
  have check := unitCode (H := M) (bitData_iff.mpr (arg.fst.pair data))
  refine (bitData_iff.mp check).congr fun i ↦ congrArg Value.bit (decide_eq_decide.mpr ?_)
  rw [em,DisplayTree.segment,Replication.rho_copies ((X i).orderIsoOfFin rfl).surjective]
  rfl

theorem testsCode (arg : Binary src (fun i ↦ capSource (H i)))
    (tree : Binary src (fun i ↦ (A i).encode)) :
    Binary src (fun i ↦ tests (A i) (Cap.rowSpace (H i))) := by
  have len : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst tree fun _ t ↦ t.snd.len
  unfold tests
  refine Binary.tab len ?_
  let d := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have mat := d.fst.seq (arg.pull Sigma.fst)
  have enc := d.fst.seq (tree.pull Sigma.fst)
  let X := fun i : Steps k ↦ (A i.1).side i.2
  have mask : Binary _ (fun i ↦ .mask (X i)) := Binary.map mat.fst (enc.pair d.snd) fun _ g ↦
    (g.fst.snd.get (i := fun i ↦ i.2) g.snd).snd.snd
  have other : Binary (fun i : Steps k ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ .mask (X i)ᶜ) := by
    refine Binary.map mat.fst mask fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  exact (unitCodeAt (H := fun i ↦ H i.1) (X := X) mat mask).pair
    (unitCodeAt (H := fun i ↦ H i.1) (X := fun i ↦ (X i)ᶜ) mat other)

private theorem splitAt (data : SP E (fun i ↦ tests (A i) (L i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (split (L i) ((A i).side (j i))))) := by
  have x := data.get (i := j) idx
  exact (x.fst.neg.conj x.snd.neg).iff fun _ ↦ Iff.rfl

theorem splitCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ tests (A i) (L i))) :
    Binary src (fun i ↦ .bit (decide (∃ l, split (L i) ((A i).side l)))) := by
  refine Binary.map seed data fun _ t ↦ ?_
  refine (t.len.any (R := fun i l ↦ split (L i) ((A i).side l)) ?_).iff fun _ ↦ Iff.rfl
  intro _ l idx
  exact splitAt (Ω := Steps k) (L := fun i ↦ L i.1) (A := fun i ↦ A i.1)
    (j := fun i ↦ i.2) (t.pull l) idx

theorem chooseSplit (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ tests (A i) (L i)))
    (ex : ∀ i, ∃ l, split (L i) ((A i).side l)) :
    Binary src (fun i ↦ .pair (.bit true) (.idx (Machine.pick (ex i)).val)) := by
  refine Binary.map seed data fun F t ↦ (Run.yes F).both <|
    t.len.selectIndex (R := fun i l ↦ split (L i) ((A i).side l)) ex ?_
  intro _ l idx
  exact splitAt (Ω := Steps k) (L := fun i ↦ L i.1) (A := fun i ↦ A i.1)
    (j := fun i ↦ i.2) (t.pull l) idx

private theorem centerAt (tree : SP E (fun i ↦ (A i).encode))
    (data : SP E (fun i ↦ tests (A i) (L i))) (idx : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide ((A i).center (L i) (u i)))) := by
  refine (data.len.all (R := fun i j ↦ (A i).meets (u i) j →
    unit (L i) ((A i).away (u i) j)) ?_).iff fun _ ↦ Iff.rfl
  intro _ t j
  have ends := (tree.snd.pull t).get (i := fun i ↦ i.2) j
  have entry := (data.pull t).get (i := fun i ↦ i.2) j
  have p := (ends.fst.eq (idx.pull t)).neg.disj entry.fst
  have q := (ends.snd.fst.eq (idx.pull t)).neg.disj entry.snd
  refine (p.conj q).iff fun i ↦ ?_
  rw [← incident]
  simp only [Fin.ext_iff]

theorem chooseCenter (seed : Binary src (fun _ ↦ Seed.seed true))
    (tree : Binary src (fun i ↦ (A i).encode))
    (data : Binary src (fun i ↦ tests (A i) (L i)))
    (ex : ∀ i, ∃ v, (A i).center (L i) v) :
    Binary src (fun i ↦ .idx (Machine.pick (ex i)).val) := by
  refine Binary.map seed (tree.pair data) fun _ t ↦ t.fst.fst.selectIndex
    (R := fun i ↦ (A i).center (L i)) ex ?_
  intro _ l idx
  exact centerAt (Ω := Steps m) (L := fun i ↦ L i.1) (A := fun i ↦ A i.1)
    (u := fun i ↦ i.2) (t.fst.pull l) (t.snd.pull l) idx

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
