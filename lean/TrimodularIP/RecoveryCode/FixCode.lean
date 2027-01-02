import TrimodularIP.RecoveryCode.Prefix

/-! # Threshold calls on trial fixings -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

variable {j : ∀ i, Fin (m i)} {b' : Ω → Bool}

theorem fixCode (arg : SP E (fun i ↦ (X i).encoded (w i)))
    (hj : SP E (fun i ↦ .idx (j i).val)) (hb : SP E (fun i ↦ .bit (b' i))) :
    SP E (fun i ↦ ((X i).fixRow (j i) (b' i)).encoded (w i)) := by
  have yes : SP E (fun i ↦ .bit (decide (b' i = true))) := hb.congr fun _ ↦ by simp
  refine Run.both (P := fun _ _ ↦ True) ?_ (Run.both (P := fun _ _ ↦ True) ?_ (Run.both (P := fun _ _ ↦ True) ?_ arg.snd.snd.snd))
  · refine arg.fst.len.vec fun D t hi ↦ ?_
    have change := (hi.eqFin (hj.pull t)).conj (yes.pull t)
    have row : SP D (fun i ↦ .integerVector ((X i.1).Q i.2)) := (arg.fst.pull t).line hi
    refine (change.ite (negProgram row) row).congr fun i ↦ ?_
    split <;> rename_i he <;> apply congrArg Value.integerVector <;>
      ext k <;> simp [fixRow,he]
  · refine arg.snd.fst.len.vector fun D t hi ↦ ?_
    have change := (hi.eqFin (hj.pull t)).conj (yes.pull t)
    have y := (arg.snd.fst.pull t).entry hi
    exact (change.iteQ ((Run.oneQ D).subQ y) y).congr fun i ↦ by simp [fixRow]
  refine arg.fst.len.vec fun D t hi ↦ ?_
  exact ((hi.eqFin (hj.pull t)).disj ((arg.snd.snd.fst.pull t).get (i := fun i ↦ i.2) hi)).iff
    fun _ ↦ Set.mem_insert_iff.symm

theorem fixNextCode {q : Tester} (test : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (ht : Binary src (fun i ↦ .rat (t i))) (hT : Binary src (fun i ↦ token (m i) (T i)))
    (hj : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ (fixNext (fun U z k ↦ q U (w i) z k) (t i) (T i)
      (X i) (j i)).encoded (w i)) := by
  have pref := arg.pair hj
  let C := fun i ↦ j i ∈ (X i).fixed
  have keep : Binary src (fun i ↦ .bit (decide (C i))) :=
    Binary.map seed pref fun _ g ↦ g.fst.snd.snd.fst.get (i := j) g.snd
  refine Binary.split (C := C) keep ?_ ?_
  · exact (arg.pull Subtype.val).congr fun i ↦ by rw [fixNext,ite_eq_left i.property]
  let π := Subtype.val (p := fun i ↦ ¬ C i)
  have zero := Binary.map seed pref fun D a ↦
    fixCode (X := X) (w := w) (j := j) a.fst a.snd (Run.no D)
  have ht' := invoke (w := w) test (fun i ↦ fixRow_admissible (hx i) (j i) false)
    hl seed zero ht hT
  refine Binary.map (seed.pull π) ((pref.pair ht').pull π) fun D g ↦ ?_
  have flip : SP D (fun i ↦ .bit (!q ((X i.val).fixRow (j i.val) false)
      (w i.val) (t i.val) (T i.val))) := g.snd.inst .not fun _ ↦ rfl
  refine (fixCode (X := fun i ↦ X i.val) (w := fun i ↦ w i.val) (j := fun i ↦ j i.val)
    g.fst.fst g.fst.snd flip).congr fun i ↦ ?_
  rw [fixNext,ite_eq_right i.property]

end GroupOptimization.TrimodularIP.UnitBox.Recovery
