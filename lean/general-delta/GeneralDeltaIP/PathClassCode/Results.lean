import GeneralDeltaChallenges.PathClassCode
import GeneralDeltaIP.PathTrial.Results
import GeneralDeltaIP.BinaryProduct.Results
import GroupOptimization.Tape.Tables

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix GroupSFM GroupSFM.Machine PathCube BinaryCode PathPlacement
open scoped Classical

theorem padCode : PadCode := by
  intro t Ω D n x data
  refine Run.fixedVector fun j ↦ ?_
  have found : SP D (fun i ↦ .bit (decide (∃ k : Fin (n i), k.val = j.val ∧ x i k ≠ 0))) := by
    refine data.len.any fun E l k ↦ ?_
    exact (k.eq (Run.const E j.val)).conj ((data.pull l).get (i := fun i ↦ i.2) k)
  refine found.iff fun i ↦ ?_
  constructor
  · rintro ⟨k,eq,ne⟩
    have lt : j.val < n i := eq ▸ k.isLt
    rw [pad,dite_eq_left lt,show (⟨j.val,lt⟩ : Fin (n i)) = k from Fin.ext eq.symm]
    exact ne
  intro ne
  by_cases lt : j.val < n i
  · exact ⟨⟨j.val,lt⟩,rfl,by simpa [pad,lt] using ne⟩
  simp [pad,lt] at ne

variable {Ω : Type} {D : Env Ω} {t : ℕ}

private theorem fixedEq {x : Ω → Bits t} (data : SP D (fun i ↦ vector (x i)))
    (v : Bits t) : SP D (fun i ↦ .bit (decide (x i = v))) := by
  refine (Run.fixedAll (P := fun i j ↦ x i j = v j) ?_).iff (fun _ ↦ funext_iff.symm)
  intro j
  have entry := data.get (i := fun _ ↦ j) (Run.const D j.val)
  by_cases zero : v j = 0
  · exact entry.neg.iff fun _ ↦ by simp [zero]
  exact entry.iff fun i ↦ (by decide : ∀ a b : ZMod 2, b ≠ 0 → (a ≠ 0 ↔ a = b))
    _ _ zero

private theorem cellCode {T : Ω → Table t} {u : Ω → Bits t} {v : Ω → Bits (height t)}
    (tab : SP D (fun i ↦ tableIndex t (T i))) (first : SP D (fun i ↦ vector (u i)))
    (last : SP D (fun i ↦ vector (v i))) :
    SP D (fun i ↦ .pair (.bit (decide (T i (u i,v i) = none)))
      (.idx (number t (u i,T i (u i,v i))).val)) := by
  let k := fun i ↦ (T i,u i,v i)
  refine Run.finiteBranch (key := k)
    (body := fun a _ ↦ .pair (.bit (decide (a.1 a.2 = none)))
      (.idx (number t (a.2.1,a.1 a.2)).val)) ?_ ?_
  · intro a
    have test := tab.eq (Run.const D ((Fintype.equivFin (Table t)) a.1).val)
    refine (test.conj ((fixedEq first a.2.1).conj (fixedEq last a.2.2))).iff fun i ↦ ?_
    constructor
    · exact fun h ↦ Prod.ext ((Fintype.equivFin (Table t)).injective (Fin.ext h.1))
        (Prod.ext h.2.1 h.2.2)
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
  · intro a
    refine Run.both (P := fun _ _ ↦ True) ?_ (Run.const D _)
    cases decide (a.1 a.2 = none)
    · exact Run.no D
    · exact Run.yes D

theorem planCode : PlanCode := by
  intro t Ω D r n s F R B T data mask tab
  have cols : SP D (fun i ↦ .idx (n i)) := data.fst.snd.fst
  have full := transposeCode data.snd cols
  have viewRows := transposeCode (PathShift.rowsCode data.fst.snd.snd mask) cols
  have cells : SP D (fun i ↦ .vec (n i) fun j ↦
      .pair (.bit (decide (T i (key t (F i) (R i) (B i) j) = none)))
        (.idx ((plan t (F i) (R i) (B i) (T i)).group j).val)) := by
    refine cols.vec fun _ l j ↦ ?_
    exact cellCode (tab.pull l)
      (padCode t ((full.pull l).get (i := fun i ↦ i.2) j))
      (padCode (height t) ((viewRows.pull l).get (i := fun i ↦ i.2) j))
  refine Run.both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine cols.mask fun _ l j ↦ ?_
    exact ((cells.pull l).get (i := fun i ↦ i.2) j).fst.iff fun _ ↦ by simp [plan]
  · refine cols.vec fun _ l j ↦ ?_
    exact ((cells.pull l).get (i := fun i ↦ i.2) j).snd
  · simp only [plan,tagList]
    exact Run.fixedVector fun _ ↦ Run.const D _
  · simp only [plan,tagList]
    exact Run.fixedVector fun _ ↦ Run.const D _

end GroupOptimization.GeneralDeltaIP.PathClass
