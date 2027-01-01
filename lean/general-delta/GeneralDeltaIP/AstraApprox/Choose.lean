import GeneralDeltaIP.AstraApprox.Cuts
import GeneralDeltaIP.AstraApprox.Flags

/-! # Theorem B. Use the exact option where available, then a complementary option. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Cuts

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Assembly Packing
open private forkAt chooseCenter from GeneralDeltaIP.DisplayPivot.Results

def reply {n : ℕ} (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  Value.pair (.bit true) (.pair (.mask X)
    (.pair (.bit (takeLeft L W X)) (.bit (takeRight L W X))))

def step {n b k : ℕ} (L : Rational n) (W : Space n) (S : SignedTree n b k)
    (home : Fin n → Fin b) (v : Value) :=
  (∃ u : Fin b, DisplayTree.ready L W S home u ∧ v = .pair (.bit false) (.idx u.val)) ∨
  ∃ (X : Finset (Fin n)) (p q : Bool), Sharp L W X p q ∧
    v = .pair (.bit true) (.pair (.mask X) (.pair (.bit p) (.bit q)))

variable {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {L : ∀ i, Rational (n i)} {W : ∀ i, Space (n i)}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem chooseFork (dim : SP E (fun i ↦ .idx (n i)))
    (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (own : ∀ i, Owns (S i) (home i))
    (ex : ∀ i, ∃ j, fork (L i) (W i) (branch (S i) (home i) j)) :
    SP E (fun i ↦ reply (L i) (W i) (branch (S i) (home i) (Machine.pick (ex i)))) := by
  let j := fun i ↦ Machine.pick (ex i)
  let X := fun i ↦ branch (S i) (home i) (j i)
  have idx := data.len.selectIndex
    (R := fun i j ↦ fork (L i) (W i) (branch (S i) (home i) j)) ex
    (fun _ t a ↦ forkAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
      (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2) (data.pull t) a)
  have mask := branchCode (j := j) own dim tree idx
  have entry := data.get (i := j) idx
  have l : SP E (fun i ↦ .bit (takeLeft (L i) (W i) (X i))) :=
    entry.fst.fst.neg.conj (entry.fst.snd.disj entry.snd.fst.neg)
  have r : SP E (fun i ↦ .bit (takeRight (L i) (W i) (X i))) :=
    entry.snd.fst.neg.conj (entry.snd.snd.disj entry.fst.snd)
  exact (Run.yes E).both (mask.both (l.both r))

theorem pivot (dim : SP E (fun i ↦ .idx (n i)))
    (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (own : ∀ i, Owns (S i) (home i))
    (low : ∀ i j, cutOrder (W i) (↑(branch (S i) (home i) j)) ≤ 2) :
    ∃ y, SP E y ∧ ∀ i, step (L i) (W i) (S i) (home i) (y i) := by
  let test := fun i j ↦ fork (L i) (W i) (branch (S i) (home i) j)
  let C := fun i ↦ ∃ j, test i j
  have center (i) (h : ¬ C i) : ∃ u, ready (L i) (W i) (S i) (home i) u :=
    (forkOrCenter (L i) (W i) (S i) (home i)).resolve_left h
  let y := fun i ↦ if h : C i then
      reply (L i) (W i) (branch (S i) (home i) (Machine.pick h))
    else Value.pair (.bit false) (.idx (Machine.pick (center i h)).val)
  have check : SP E (fun i ↦ .bit (decide (C i))) := by
    refine (data.len.any (R := test) ?_).iff fun _ ↦ Iff.rfl
    intro _ l j
    exact forkAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
      (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2) (data.pull l) j
  refine ⟨y,check.branchOn ?_ ?_,fun i ↦ ?_⟩
  · intro F l
    have selected := chooseFork (Ω := {i // C i}) (E := F)
      (L := fun i ↦ L i.val) (W := fun i ↦ W i.val)
      (S := fun i ↦ S i.val) (home := fun i ↦ home i.val)
      (dim.pull l) (tree.pull l) (data.pull l) (fun i ↦ own i.val) (fun i ↦ i.property)
    exact selected.congr fun i ↦ (show y i.val = _ from dite_eq_left i.property).symm
  · intro F l
    have selected := chooseCenter (Ω := {i // ¬ C i}) (E := F)
      (L := fun i ↦ L i.val) (W := fun i ↦ W i.val)
      (S := fun i ↦ S i.val) (home := fun i ↦ home i.val)
      (tree.pull l) (data.pull l) (fun i ↦ center i.val i.property)
    exact selected.congr fun i ↦ (show y i.val = _ from dite_eq_right i.property).symm
  unfold y
  split
  · rename_i h
    exact .inr ⟨_,_,_,sharp (Machine.pick_spec h) (low i _),rfl⟩
  rename_i h
  exact .inl ⟨_,Machine.pick_spec (center i h),rfl⟩


end GroupOptimization.GeneralDeltaIP.Astra.Approx.Cuts
