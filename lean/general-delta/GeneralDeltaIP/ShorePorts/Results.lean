import GeneralDeltaChallenges.ShoreIndex
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! The port number determines a block and one of its three channel coordinates. -/

namespace GroupOptimization.GeneralDeltaIP.Shore

open Matrix PortMap GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

private theorem triple {s : Ω → Fin 3} {x y z : Ω → ℤ}
    (key : SP E (fun i ↦ .idx (s i).val))
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .rat (y i)))
    (c : SP E (fun i ↦ .rat (z i))) :
    SP E (fun i ↦ .rat (![x i,y i,z i] (s i) : ℤ)) := by
  refine ((key.eq (Run.zero E)).ite a ((key.eq (Run.one E)).ite b c)).congr fun i ↦ ?_
  generalize s i = t
  fin_cases t <;> rfl

private theorem entries (pos : Position) {S : ∀ i, Family (n i)}
    {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)}
    {e : ∀ i, Fin (n i) ≃ Cells (S i)} {x : ∀ i, Fin (n i)}
    {k : ∀ i, Fin (n i * 3)}
    (sets : SP E (fun i ↦ masks (S i))) (data : SP E (fun i ↦ blocks (S i) (D i)))
    (ok : ∀ i, ⇑(e i).symm = physical (S i))
    (col : SP E (fun i ↦ .idx (x i).val)) (key : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (send (D i) (e i (x i)) (ports (n i) (k i)))) ∧
    SP E (fun i ↦ .rat (receive (D i) (ports (n i) (k i)) (e i (x i)))) := by
  obtain ⟨a,j,atCell,group,localKey⟩ := pos (x := x) sets col ok
  let u (i) : Fin (n i) × Fin 3 := finProdFinEquiv.symm (k i)
  have same : SP E (fun i ↦ .bit (decide (a i = (u i).1))) :=
    group.eqFin (sets.len.gridRow (Run.const E 3) key)
  have index : SP E (fun i ↦ .idx (u i).2.val) := (Run.const E 3).unpackVertex sets.len key
  have board := data.get (i := a) group
  have atPort (i) : ports (n i) (k i) = .inl (u i) := rfl
  constructor
  · have X := board.snd.fst.entry (j := j) localKey
    have Y := board.snd.snd.entry (j := j) localKey
    have read := triple (s := fun i ↦ (u i).2)
      (z := fun i ↦ (D i (a i)).x (j i) + (D i (a i)).y (j i))
      index X Y ((X.addQ Y).congr fun _ ↦ by simp)
    refine (same.ite read (Run.zeroQ E)).congr fun i ↦ ?_
    rw [atCell,atPort]
    by_cases h : a i = (u i).1 <;> simp [send,h]
  have A := board.fst.snd.fst.entry (j := j) localKey
  have B := board.fst.snd.snd.entry (j := j) localKey
  have write := triple (s := fun i ↦ (u i).2) (z := fun _ ↦ 0) index A B
    ((Run.zeroQ E).congr fun _ ↦ by simp)
  refine (same.ite write (Run.zeroQ E)).congr fun i ↦ ?_
  rw [atCell,atPort]
  by_cases h : a i = (u i).1
  · simp [receive,h]
  simp [receive,h,Ne.symm h]

theorem toPortsOf (pos : Position) : ToPorts := by
  intro Ω E n S p D e sets data ok
  have dim := sets.len.mul (Run.const E 3)
  constructor
  · refine sets.len.vec fun _ l x ↦ (dim.pull l).vector fun _ m k ↦ ?_
    exact (entries pos (x := fun i ↦ i.1.2) (k := fun i ↦ i.2)
      (sets.pull (m.trans l)) (data.pull (m.trans l)) (fun i ↦ ok i.1.1) (x.pull m) k).1
  refine dim.vec fun _ l k ↦ (sets.len.pull l).vector fun _ m x ↦ ?_
  exact (entries pos (x := fun i ↦ i.2) (k := fun i ↦ i.1.2)
    (sets.pull (m.trans l)) (data.pull (m.trans l)) (fun i ↦ ok i.1.1) x (k.pull m)).2

end GroupOptimization.GeneralDeltaIP.Shore
