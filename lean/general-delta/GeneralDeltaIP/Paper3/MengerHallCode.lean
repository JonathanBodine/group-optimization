import GeneralDeltaIP.Paper3.MengerHall
import GroupOptimization.Minimization.OracleWidth

/-! # Strongly polynomial compilation of the Hall tests and row restrictions -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

def encode {n : ℕ} (R : Table n) :=
  Value.vec n fun x ↦ .vec n fun y ↦ .bit (decide (R x y))

variable {Ω : Type} {E : Env Ω} {n p : Ω → ℕ}
  {R : ∀ i, Table (n i)} {L : ∀ i, Finset (Fin (n i))}
  {x y : ∀ i, Fin (n i)}

theorem entryCode (data : SP E fun i ↦ encode (R i))
    (row : SP E fun i ↦ .idx (x i).val) (col : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ .bit (decide (R i (x i) (y i))) :=
  (data.get (i := x) row).get (i := y) col

theorem neighborsCode (data : SP E fun i ↦ encode (R i))
    (left : SP E fun i ↦ .mask (L i)) :
    SP E fun i ↦ .mask (neighbors (R i) (L i)) := by
  refine left.len.mask fun _ l hy ↦ ?_
  refine ((left.len.pull l).any (R := fun (i : Steps n) x ↦ x ∈ L i.1 ∧ R i.1 x i.2) ?_).iff
    fun _ ↦ (mem_neighbors _).symm
  intro _ r hx
  exact ((left.pull (r.trans l)).mem hx).conj
    (entryCode (data.pull (r.trans l)) hx (hy.pull r))

theorem testCode (data : SP E fun i ↦ encode (R i)) :
    SP E fun i ↦ .mask (test (R i)) := by
  obtain ⟨_,ev⟩ := Evaluates.build (f := fun i ↦ slack (R i)) data.len
    fun l _ hx ↦ (neighborsCode (data.pull l) hx).card.castQ.subQ hx.card.castQ
  exact Schrijver.program data.len ev fun _ ↦ submodular _

theorem feasibleCode (data : SP E fun i ↦ encode (R i)) :
    SP E fun i ↦ .bit (decide (feasible (R i))) := by
  have h := testCode data
  exact (h.card.le (neighborsCode data h).card).iff fun _ ↦ Iff.rfl

theorem pinCode (data : SP E fun i ↦ encode (R i))
    (pos : SP E fun i ↦ .idx (p i)) (choice : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ encode (pin (R i) (p i) (y i)) := by
  unfold encode
  refine data.len.vec fun _ l hx ↦ (data.len.pull l).vec fun _ r hy ↦ ?_
  have h := entryCode (data.pull (r.trans l)) (hx.pull r) hy
  exact (h.conj (((hx.eq (pos.pull l)).pull r).imp (hy.eqFin (choice.pull (r.trans l))))).iff
    fun _ ↦ Iff.rfl

theorem advanceCode (data : SP E fun i ↦ encode (R i))
    (pos : SP E fun i ↦ .idx (p i)) :
    SP E fun i ↦ encode (advance (R i) (p i)) := by
  have yes := data.len.any (R := fun i z ↦ feasible (pin (R i) (p i) z))
    fun _ l hz ↦ feasibleCode (pinCode (data.pull l) (pos.pull l) hz)
  refine yes.branchOn ?_ ?_
  · intro _ l
    have hz := (data.len.pull l).selectIndex (R := fun i z ↦ feasible (pin (R i.1) (p i.1) z))
      (fun i ↦ i.2) fun _ r h ↦ feasibleCode (pinCode (data.pull (r.trans l))
        (pos.pull (r.trans l)) h)
    exact (pinCode (data.pull l) (pos.pull l) hz).congr fun i ↦ by
      rw [advance,dite_eq_left i.2]
  · intro _ l
    exact (data.pull l).congr fun i ↦ by rw [advance,dite_eq_right i.2]

theorem sweepCode (data : SP E fun i ↦ encode (R i)) :
    SP E fun i ↦ encode (sweep (R i) (n i)) := by
  let state := fun i t ↦ encode (sweep (R i) t)
  have store : Storage E n state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state,encode,Value.words,Value.width]
    · have a := data.len.idx_time
      exact (((a.mul ((a.add a).add (.const 1))).add a).add (.const 1)).pull Sigma.fst
    · exact (.const 0 : GroupSFM.Machine.Small _ _ _).mono fun _ ↦
        Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  have init : SP E (fun i ↦ state i 0) := data
  refine data.len.fold init store fun _ _ j current ↦ ?_
  exact advanceCode (R := fun i : Steps n ↦ sweep (R i.1) i.2.val) current j

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
