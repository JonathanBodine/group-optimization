import GeneralDeltaIP.Paper6.BalanceRecover

/-! # Site components and ownership programs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical



theorem touch_iff (J : Task) j v : J.touch j v ↔ ∃ k, (pathMatrix (J.A j) k v : ℚ) ≠ 0 := by
  constructor
  · rintro ⟨k,b,h⟩
    exact ⟨k,by cases b <;> simp [pathMatrix,h,Terminals.pin,Gain.Reading.unit,Stable.Box.act]⟩
  rintro ⟨k,h⟩
  cases e : J.A j k with
  | none => simp [pathMatrix,e,Terminals.pin] at h
  | some z =>
    by_cases eq : v = z.1
    · exact ⟨k,z.2,by rw [eq,e]⟩
    simp [pathMatrix,e,Terminals.pin,Gain.Reading.unit,eq] at h

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}


    {b : ∀ i, (J i).Piece} {j : ∀ i, Fin (J i).s} {v : ∀ i, Fin (J i).n}

theorem touchCode (arg : SP E (fun i ↦ paths (J i).A))
    (t : SP E (fun i ↦ .idx (j i).val)) (u : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide ((J i).touch (j i) (v i)))) := by
  have h := arg.get t
  refine (h.len.any (R := fun i k ↦ (pathMatrix ((J i).A (j i)) k (v i) : ℚ) ≠ 0)
    ?_).iff (fun i ↦ (touch_iff _ _ _).symm)
  intro F l a
  exact ((((h.pull l).get a).get (u.pull l)).eqQ (Run.zeroQ F)).neg

theorem adjCode (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ .mat (J i).adjacency) := by
  have n := arg.snd.snd.snd.snd.len
  have A := arg.snd.snd.fst
  refine n.vec fun F l x ↦ (n.pull l).vector fun H r y ↦ ?_
  let P := fun (i : Steps (fun i : Steps (fun i ↦ (J i).n) ↦ (J i.1).n)) j ↦
    (J i.1.1).touch j i.1.2 ∧ (J i.1.1).touch j i.2
  have a := A.pull (r.trans l)
  have test := a.len.any (R := P) fun D t z ↦
    (touchCode (E := D) (J := fun i ↦ J i.1.1.1) (j := fun i ↦ i.2) (v := fun i ↦ i.1.1.2)
      (a.pull t) z ((x.pull r).pull t)).conj
    (touchCode (E := D) (J := fun i ↦ J i.1.1.1) (j := fun i ↦ i.2) (v := fun i ↦ i.1.2)
      (a.pull t) z (y.pull t))
  refine (test.ite (Run.oneQ H) (Run.zeroQ H)).congr fun i ↦ ?_
  simp [Task.adjacency,P,apply_ite Value.rat]

theorem siteCode (arg : SP E (fun i ↦ (J i).input))
    (w : SP E (fun i ↦ .idx (b i).val)) (u : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide ((J i).site (b i) (v i)))) := by
  have h := adjCode arg
  refine (h.len.any (R := fun i a ↦ a.castSucc = b i ∧ v i ∈ Slice.cell (J i).adjacency a) ?_).iff fun _ ↦ Iff.rfl
  intro F l a
  exact (a.eqFin (i := fun i ↦ i.2.castSucc) (w.pull l)).conj
    (Slice.cellCode (E := F) (a := fun i ↦ i.2) (b := fun i ↦ v i.1) (h.pull l) a (u.pull l))

theorem ownsCode (arg : SP E (fun i ↦ (J i).input))
    (w : SP E (fun i ↦ .idx (b i).val)) (t : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((J i).owns (b i) (j i)))) := by
  have n := arg.snd.snd.snd.snd.len
  have m := arg.snd.snd.fst
  refine ((n.any (R := fun i v ↦ (J i).touch (j i) v ∧ (J i).site (b i) v) ?_).disj
    ((w.eqFin (j := fun i ↦ Fin.last (J i).n) n).conj (n.any
      (R := fun i v ↦ (J i).touch (j i) v) ?_).neg)).iff fun _ ↦ Iff.rfl
  · intro F l a
    exact (touchCode (E := F) (J := fun i ↦ J i.1) (j := fun i ↦ j i.1) (v := fun i ↦ i.2)
      (m.pull l) (t.pull l) a).conj (siteCode (E := F) (J := fun i ↦ J i.1) (b := fun i ↦ b i.1) (v := fun i ↦ i.2)
        (arg.pull l) (w.pull l) a)
  intro F l a
  exact touchCode (E := F) (J := fun i ↦ J i.1) (j := fun i ↦ j i.1) (v := fun i ↦ i.2)
    (m.pull l) (t.pull l) a

theorem ownerCode (arg : SP E (fun i ↦ (J i).input))
    (t : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx ((J i).owner (j i)).val) := by
  have n := arg.snd.snd.snd.snd.len.add (Run.one E)
  have h := n.selectIndex (R := fun i b ↦ (J i).owns b (j i))
    (fun i ↦ ((J i).partition (j i)).exists) fun F l a ↦
      ownsCode (E := F) (J := fun i ↦ J i.1) (b := fun i ↦ i.2) (j := fun i ↦ j i.1) (arg.pull l) a (t.pull l)
  refine h.congr fun i ↦ ?_
  rw [((J i).owner_eq).mp (pick_spec (((J i).partition (j i)).exists))]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
