import GeneralDeltaChallenges.DisplayReport
import GeneralDeltaIP.DisplayOrient.Results
import GeneralDeltaIP.DisplayBranch.Results
import GroupOptimization.Minimization.Selection

/-! # Choosing a fork or a center from the branch reports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Binary GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing
open scoped Classical

variable {n b k : ℕ} {L : Rational n} {W : Space n}

private def pinFrom (L : Rational n) (W : Space n) (Y : Set (Fin n)) :=
  decide (¬ exactSide (project L Y) (project W Y))

private theorem changeInst {ι : Type} {h k : Fintype ι}
    {A : Submodule ℚ (ι → ℚ)} {B : Submodule (ZMod 2) (ι → ZMod 2)} :
    @exactSide ι h A B ↔ @exactSide ι k A B := by
  rw [Subsingleton.elim h k]

private theorem choosePin {X Y : Set (Fin n)} (eq : Y = Xᶜ) (bad : ¬ clean L W Y) :
    fallback L W X (pinFrom L W Y) := by
  subst Y
  unfold pinFrom fallback
  split
  · rename_i h
    exact fun h' ↦ (of_decide_eq_true h) (changeInst.mp h')
  rename_i h
  exact fun h' ↦ bad ⟨not_not.mp (fun no ↦ h (decide_eq_true no)),changeInst.mp h'⟩

private def answer (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  Value.pair (.bit true) (.pair (.mask X)
    (.pair (.bit (pinFrom L W (↑Xᶜ))) (.bit (pinFrom L W (↑X)))))

private theorem answer_ok {S : SignedTree n b k} {home : Fin n → Fin b}
    {X : Finset (Fin n)} (low : cutOrder W (↑X) ≤ 2) (bad : fork L W X) :
    pivot L W S home (answer L W X) := by
  have right : ¬ clean L W (↑Xᶜ) := by rw [coe_compl]; exact bad.2
  exact .inr ⟨X,_,_,forkStep low (choosePin (coe_compl X) right)
    (choosePin (compl_compl _).symm bad.1),rfl⟩

private theorem incident_ok (L : Rational n) (W : Space n)
    (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) (j : Fin k) :
    ((¬ S.tree.parent j = u ∨ clean L W (↑(branch S home j))) ∧
     (¬ S.tree.child j = u ∨ clean L W (↑(branch S home j)ᶜ))) ↔
    (S.incident u j → clean L W (↑(shore S home u j))) := by
  constructor
  · rintro ⟨a,d⟩ (rfl|rfl)
    · rw [shore_parent]
      exact a.resolve_left (not_not.mpr rfl)
    rw [shore_child]
    exact d.resolve_left (not_not.mpr rfl)
  intro ok
  refine ⟨or_iff_not_imp_left.mpr fun h ↦ ?_,or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  · rw [← not_not.mp h] at ok
    rw [← shore_parent]
    exact ok (.inl rfl)
  rw [← not_not.mp h] at ok
  rw [← shore_child]
  exact ok (.inr rfl)

section Code

variable {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {L : ∀ i, Rational (n i)} {W : ∀ i, Space (n i)}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem cleanCode {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ flags (L i) (W i) (X i))) :
    SP E (fun i ↦ .bit (decide (clean (L i) (W i) (↑(X i))))) :=
  (data.fst.conj data.snd).iff fun _ ↦ and_congr changeInst changeInst

private theorem pinCode {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ flags (L i) (W i) (X i))) :
    SP E (fun i ↦ .bit (pinFrom (L i) (W i) (↑(X i)))) :=
  data.fst.neg.iff fun _ ↦ not_congr changeInst

private theorem forkCode {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ .pair (flags (L i) (W i) (X i)) (flags (L i) (W i) (X i)ᶜ))) :
    SP E (fun i ↦ .bit (decide (fork (L i) (W i) (X i)))) := by
  have left := cleanCode (L := L) (W := W) (X := X) data.fst
  have right := cleanCode (L := L) (W := W) (X := fun i ↦ (X i)ᶜ) data.snd
  exact (left.neg.conj right.neg).iff fun i ↦ by rw [coe_compl]; exact Iff.rfl

private theorem centerCode {u : ∀ i, Fin (b i)}
    (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (idx : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (ready (L i) (W i) (S i) (home i) (u i)))) := by
  refine (data.len.all (R := fun i j ↦ (S i).incident (u i) j →
    clean (L i) (W i) (↑(shore (S i) (home i) (u i) j))) ?_).iff fun _ ↦ Iff.rfl
  intro _ t j
  have ends := (tree.fst.snd.pull t).get (i := fun i ↦ i.2) j
  have entry := (data.pull t).get (i := fun i ↦ i.2) j
  let X := fun i : Steps k ↦ branch (S i.1) (home i.1) i.2
  have a := cleanCode (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1) (X := X) entry.fst
  have d := cleanCode (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
    (X := fun i ↦ (X i)ᶜ) entry.snd
  have p := (ends.fst.eq (idx.pull t)).neg.disj a
  have q := (ends.snd.eq (idx.pull t)).neg.disj d
  refine (p.conj q).iff fun i ↦ ?_
  rw [← incident_ok]
  simp only [Fin.ext_iff,X]

private theorem forkAt {j : ∀ i, Fin (k i)}
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (fork (L i) (W i) (branch (S i) (home i) (j i))))) :=
  forkCode (L := L) (W := W) (X := fun i ↦ branch (S i) (home i) (j i))
    (data.get (i := j) idx)

private theorem chooseFork (dim : SP E (fun i ↦ .idx (n i)))
    (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (own : ∀ i, Owns (S i) (home i))
    (ex : ∀ i, ∃ j, fork (L i) (W i) (branch (S i) (home i) j)) :
    SP E (fun i ↦ answer (L i) (W i) (branch (S i) (home i) (Machine.pick (ex i)))) := by
  let j := fun i ↦ Machine.pick (ex i)
  let X := fun i ↦ branch (S i) (home i) (j i)
  have idx := data.len.selectIndex
    (R := fun i j ↦ fork (L i) (W i) (branch (S i) (home i) j)) ex
    (fun _ t a ↦ forkAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
      (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2) (data.pull t) a)
  have mask := branchCode (j := j) own dim tree idx
  have entry := data.get (i := j) idx
  have left := pinCode (L := L) (W := W) (X := fun i ↦ (X i)ᶜ) entry.snd
  have right := pinCode (L := L) (W := W) (X := X) entry.fst
  exact (Run.yes E).both (mask.both (left.both right))

private theorem chooseCenter (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (ex : ∀ i, ∃ u, ready (L i) (W i) (S i) (home i) u) :
    SP E (fun i ↦ .pair (.bit false) (.idx (Machine.pick (ex i)).val)) := by
  refine (Run.no E).both <| tree.snd.len.selectIndex
    (R := fun i ↦ ready (L i) (W i) (S i) (home i)) ex ?_
  intro _ l idx
  exact centerCode (Ω := Steps b) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
    (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (u := fun i ↦ i.2)
    (tree.pull l) (data.pull l) idx

end Code

theorem pivotCode : PivotCode := by
  intro Ω E n b k L W S home dim tree data own low
  let test := fun i j ↦ fork (L i) (W i) (branch (S i) (home i) j)
  let C := fun i ↦ ∃ j, test i j
  have center (i) (h : ¬ C i) : ∃ u, ready (L i) (W i) (S i) (home i) u :=
    (forkOrCenter (L i) (W i) (S i) (home i)).resolve_left h
  let y := fun i ↦ if h : C i then
      answer (L i) (W i) (branch (S i) (home i) (Machine.pick h))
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
    exact answer_ok (low i _) (Machine.pick_spec h)
  rename_i h
  exact .inl ⟨_,Machine.pick_spec (center i h),rfl⟩

end GroupOptimization.GeneralDeltaIP.DisplayTree
