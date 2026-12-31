import GeneralDeltaChallenges.PathOptionsCode
import GeneralDeltaIP.BinaryAdvance.Basic
import GeneralDeltaIP.PathAttach.Results
import GroupOptimization.Minimization.BatchProgram

namespace GroupOptimization.GeneralDeltaIP.PathPlacement.Tests

open Matrix Finset GroupSFM GroupSFM.Machine BinaryCode PathCube
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)}
    {A : ∀ i, Finset (Fin (r i))} {j l : ∀ i, Fin (n i)}

theorem equal {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem kept (data : SP E (fun i ↦ input (D i) (P i))) (mask : SP E (fun i ↦ .mask (A i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ vector (keep (A i) ((D i).col (j i)))) := by
  have cols := transposeCode data.fst.snd.snd data.fst.snd.fst
  have x := cols.get (i := j) idx
  refine mask.len.vec fun _ l h ↦ ?_
  refine (((mask.pull l).mem h).conj ((x.pull l).get (i := fun i ↦ i.2) h)).iff fun i ↦ ?_
  simp [keep]

theorem same (data : SP E (fun i ↦ (P i).encode))
    (a : SP E (fun i ↦ .idx (j i).val)) (b : SP E (fun i ↦ .idx (l i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).same (j i) (l i)))) := by
  have ids := data.fst.snd
  exact ((data.fst.fst.mem a).neg.conj ((data.fst.fst.mem b).neg.conj
    ((ids.get (i := j) a).eqFin (ids.get (i := l) b)))).iff fun _ ↦ Iff.rfl

theorem changed (data : SP E (fun i ↦ input (D i) (P i))) (mask : SP E (fun i ↦ .mask (A i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (j i ∈ changing (D i) (P i) (A i)))) := by
  have first := kept data mask idx
  refine (data.fst.snd.fst.any (R := fun i l ↦ (P i).same (j i) l ∧
    keep (A i) ((D i).col (j i)) ≠ keep (A i) ((D i).col l)) ?_).iff fun i ↦ ?_
  · intro _ q l
    have second := kept (j := fun i ↦ i.2) (data.pull q) (mask.pull q) l
    exact (same (l := fun i ↦ i.2) (data.snd.pull q) (idx.pull q) l).conj
      (equal (first.pull q) second).neg
  · simp [changing]

theorem changingMask (data : SP E (fun i ↦ input (D i) (P i))) (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ .mask (changing (D i) (P i) (A i))) := by
  refine data.fst.snd.fst.mask fun _ q j ↦ ?_
  exact changed (j := fun i ↦ i.2) (data.pull q) (mask.pull q) j

theorem ends (b : Bool) (data : SP E (fun i ↦ (P i).encode))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (endpoint (P i) b ((P i).group (j i))).val) := by
  have id := data.fst.snd.get (i := j) idx
  cases b
  · exact data.snd.fst.get (i := fun i ↦ (P i).group (j i)) id
  · exact data.snd.snd.get (i := fun i ↦ (P i).group (j i)) id

private theorem testMin {C : ∀ i, Finset (Fin (n i))}
    (mask : SP E (fun i ↦ .mask (C i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (j i ∈ C i ∧ ∀ l ∈ C i, j i ≤ l))) := by
  refine (mask.mem idx).conj (Q := fun _ _ ↦ True) ?_
  refine mask.len.all (R := fun i l ↦ l ∈ C i → j i ≤ l) fun _ q l ↦ ?_
  exact ((mask.pull q).mem l).imp ((idx.pull q).le l)

theorem send (b s : Bool) (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (sends (D i) (P i) (A i) b s (j i)))) := by
  let C := fun i ↦ changing (D i) (P i) (A i)
  let dest := fun i t (v : Fin (n i)) ↦ endpoint (P i) t ((P i).group v)
  have active : SP E (fun i ↦ .mask (C i)) := changingMask data mask
  have target := ends s data.snd idx
  have matched : SP E (fun i ↦ .bit (decide (∃ v, (v ∈ C i ∧ ∀ l ∈ C i, v ≤ l) ∧
      dest i s (j i) = dest i b v))) := by
    refine active.len.any fun _ q v ↦ ?_
    have minimal := testMin (j := fun i ↦ i.2) (active.pull q) v
    have cand := ends b (j := fun i ↦ i.2) (data.snd.pull q) v
    exact minimal.conj ((target.pull q).eqFin cand)
  refine ((data.snd.fst.fst.mem idx).neg.conj matched).iff fun i ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨v,⟨hv,least⟩,eq⟩
    have ne : (C i).Nonempty := ⟨v,hv⟩
    have sameV : v = (C i).min' ne := le_antisymm (least _ (min'_mem _ _)) (min'_le _ _ hv)
    exact ⟨ne,sameV ▸ eq⟩
  · rintro ⟨ne,eq⟩
    exact ⟨(C i).min' ne,⟨min'_mem _ _,fun _ h ↦ min'_le _ _ h⟩,eq⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement.Tests
