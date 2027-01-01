import GeneralDeltaIP.Paper4.Run

/-! # Lemma 4.7, assembly of the two outcomes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Binary DisplayTree BinaryCode RecoverRegular
open scoped Classical

private theorem atCenter {D b : ℕ} {Ω : Type} {i : Ω → Input D b}
    (data : Binary (fun z ↦ (i z).source) (fun z ↦ tests (i z).A (Cap.rowSpace (i z).H)))
    (none : ∀ z, ¬ ∃ j, split (Cap.rowSpace (i z).H) ((i z).A.side j)) :
    Procedure (fun z ↦ (i z).source) (fun z ↦ (i z).accept) := by
  let arg := Binary.arg (fun z ↦ capSource (i z).H)
    (fun z ↦ .pair (.integerMatrix (i z).T) (i z).A.encode)
  let V := fun z ↦ Cap.rowSpace (i z).H
  let W := fun z ↦ Binary.rowSpace (i z).T
  let A := fun z ↦ (i z).A
  have ex (z) : ∃ u, (A z).center (V z) u := has_center (none z)
  let u := fun z ↦ Machine.pick (ex z)
  have ctr := chooseCenter (A := A) (L := V) arg.fst.fst arg.snd.snd data ex
  obtain ⟨a,B,bin,span⟩ := comparator (T := fun z ↦ (i z).T)
    arg.fst.fst arg.fst.snd.fst arg.snd.fst (fun z ↦ (i z).tu)
  have done := run D (limit D b) (A := A) (u := u) (H := fun z ↦ (i z).H) (B := B)
    arg.fst bin arg.snd.snd ctr (fun z ↦ (i z).cap)
    (fun z ↦ by rw [span]; exact enough (i z).cap (i z).near)
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp done
  refine ((noCode arg.fst.fst).pair (ctr.pair code)).result fun z ↦ Or.inr ?_
  obtain ⟨s,r,a',H',B',trace,eH,eB,out⟩ := ok z
  rw [span] at trace eB
  refine ⟨u z,s,r,a',H',B',?_,by rw [out]⟩
  rw [eH,eB]
  exact trace.sound (i z).cap (i z).near (i z).order (Machine.pick_spec (ex z))

theorem program (D b : ℕ) : Procedure (@Input.source D b) Input.accept := by
  let arg := Binary.arg (fun i : Input D b ↦ capSource i.H)
    (fun i ↦ .pair (.integerMatrix i.T) i.A.encode)
  let L := fun i : Input D b ↦ Cap.rowSpace i.H
  let C := fun i : Input D b ↦ ∃ l, split (L i) (i.A.side l)
  have data := testsCode (A := @Input.A D b) (H := @Input.H D b) arg.fst arg.snd.snd
  have check := splitCode (A := @Input.A D b) (L := L) arg.fst.fst data
  refine Procedure.branch (C := C) check ?_ ?_
  · have choose := chooseSplit (Ω := {i // C i}) (A := fun i ↦ i.val.A)
      (L := fun i ↦ L i.val) (arg.fst.fst.pull Subtype.val)
      (data.pull Subtype.val) (fun i ↦ i.property)
    exact choose.result fun i ↦ .inl ⟨_,descend i.val.cap i.val.near (i.val.order _)
      (Machine.pick_spec i.property),rfl⟩
  exact atCenter (Ω := {i // ¬ C i}) (i := Subtype.val)
    (data.pull Subtype.val) (fun i ↦ i.property)

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

theorem capDescentOrPruning : CapDescentOrPruning :=
  fun D b _ ↦ bitRun_iff.mpr (Pruning.program D b)

end GroupOptimization.GeneralDeltaIP.Paper.S4
