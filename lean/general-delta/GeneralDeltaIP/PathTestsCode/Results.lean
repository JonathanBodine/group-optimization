import GeneralDeltaChallenges.PathOptionsCode
import GeneralDeltaIP.PathTestsCode.Marks

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Matrix Finset GroupSFM GroupSFM.Machine BinaryCode PathCube
open scoped Classical

namespace Tests

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)}
    {A : ∀ i, Finset (Fin (r i))} {j l : ∀ i, Fin (n i)}
    {z : ∀ i, Fin (1+(n i+n i)) → Bits (r i)}

theorem segmentCode (size : SP E (fun i ↦ .idx (n i)))
    (vals : SP E (fun i ↦ matrix (Matrix.of (z i)))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ vector (segment (z i) (j i))) :=
  difference (vals.get (i := fun i ↦ finish (j i)) (finishIdx size idx))
    (vals.get (i := fun i ↦ start (j i)) (startIdx idx))

private theorem compare (src : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (vals : SP E (fun i ↦ matrix (Matrix.of (z i))))
    (a : SP E (fun i ↦ .idx (j i).val)) (b : SP E (fun i ↦ .idx (l i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).same (j i) (l i) →
      segment (z i) (j i) - segment (z i) (l i) =
        keep (A i) ((D i).col (j i) - (D i).col (l i))))) := by
  have size := src.fst.snd.fst
  have left := difference (segmentCode size vals a) (segmentCode size vals b)
  have right := difference (kept src mask a) (kept src mask b)
  exact ((same src.snd a b).imp (equal left right)).iff fun _ ↦ by rw [keep_sub]

theorem checkCode (src : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (vals : SP E (fun i ↦ matrix (Matrix.of (z i)))) :
    SP E (fun i ↦ .bit (decide (check (D i) (P i) (A i) (z i)))) := by
  have size := src.fst.snd.fst
  refine (size.all (R := fun i j ↦ ∀ l, (P i).same j l → segment (z i) j - segment (z i) l =
    keep (A i) ((D i).col j - (D i).col l)) ?_).iff fun _ ↦ Iff.rfl
  intro _ u j
  refine (size.pull u).all fun F v l ↦ ?_
  exact compare (E := F) (j := fun i ↦ i.1.2) (l := fun i ↦ i.2)
    (src.pull (v.trans u)) (mask.pull (v.trans u)) (vals.pull (v.trans u)) (j.pull v) l

theorem batch (b : Bool) (src : SP E (fun i ↦ input (D i) (P i)))
    (masks : SP E (fun i ↦ .vec (r i) fun j ↦ .mask (cell (D i) (P i) j))) :
    SP E (fun i ↦ PathSlots.data (tests (D i) (P i)) b) := by
  refine masks.len.vec fun _ u j ↦ ?_
  have mask := (masks.pull u).get (i := fun i ↦ i.2) j
  have data := src.pull u
  have shifts := shiftsCode b data mask
  exact (checkCode data mask shifts).both ((insideCode data mask).both shifts)

end Tests

theorem testsCode_of (cells : CellsCode) : TestsCode := by
  intro Ω E r n k p D P data
  have masks := cells data
  have tasks := (Tests.batch false data masks).both (Tests.batch true data masks)
  exact data.fst.fst.both ((masks.len.both data.fst.snd.fst).both
    ((Tests.groupsCode data.snd).both tasks))

end GroupOptimization.GeneralDeltaIP.PathPlacement
