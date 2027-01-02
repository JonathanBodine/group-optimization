import TrimodularIP.Toolkit.SplitCode
import TrimodularIP.Toolkit.Split
import TrimodularIP.Program

/-! # Timed iteration of the mark splitting step -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

open Representatives Sites Circuits RepresentativeCode
variable {p k : Ω → ℕ} {S U : ∀ i, Finset (Fin (n i))}

theorem diffProgram (hs : SP E (fun i ↦ .mask (S i))) (hu : SP E (fun i ↦ .mask (U i))) :
    SP E (fun i ↦ .mask (S i \ U i)) := by
  refine hs.len.mask fun D t hj ↦ ?_
  exact (((hs.pull t).mem hj).conj ((hu.pull t).mem hj).neg).iff fun _ ↦ mem_sdiff.symm

theorem restProgram (H : ∀ i, SplitInput (A i) (S i) (p i))
    (hR : SP E (fun i ↦ .integerMatrix (tests (H i).tu)))
    (ht : SP E (fun i ↦ .integerVector (H i).target))
    (hs : SP E (fun i ↦ .mask (S i))) (hk : SP E (fun i ↦ .idx (k i)))
    (he : ∀ i, k i ≤ p i) :
    SP E (fun i ↦ .mask ((H i).rest (k i)).val) := by
  let s := fun i j ↦ ((H i).rest j).val
  refine hk.fold (s := fun i j ↦ .mask (s i j)) hs (Storage.masks hs.len.idx_time) ?_
  intro D t _ hr
  have hlt (i : Steps k) : i.2.val < p i.1 := lt_of_lt_of_le i.2.isLt (he i.1)
  have h := partProgram (fun i ↦ H i.1) (hR.pull t) (ht.pull t) hr
    (fun i ↦ ((H i.1).rest i.2.val).property) (fun i ↦ Nat.sub_pos_of_lt (hlt i))
  exact (diffProgram hr h).congr fun i ↦ congrArg Value.mask
    ((H i.1).rest_step (hlt i)).symm

theorem splitProgram (H : ∀ i, SplitInput (A i) (S i) (p i))
    (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hs : SP E (fun i ↦ .mask (S i))) (hp : SP E (fun i ↦ .idx (p i))) :
    SP E (fun i ↦ .vec (p i) fun j ↦ .mask ((H i).pieces j)) := by
  have hR := testsProgram hA hs.len (fun i ↦ (H i).tu)
  have ht := targetProgram H hR hs hp
  refine hp.vec fun D t hj ↦ ?_
  have hr := restProgram (fun i ↦ H i.1) (hR.pull t) (ht.pull t) (hs.pull t) hj
    (fun i ↦ i.2.isLt.le)
  exact partProgram (fun i ↦ H i.1) (hR.pull t) (ht.pull t) hr
    (fun i ↦ ((H i.1).rest i.2.val).property) (fun i ↦ Nat.sub_pos_of_lt i.2.isLt)

theorem splitAct (H : ∀ i, SplitInput (A i) (S i) (p i))
    (unit : Act E (fun _ ↦ Seed.seed true))
    (hA : Act E (fun i ↦ .integerMatrix (A i)))
    (hs : Act E (fun i ↦ .mask (S i))) (hp : Act E (fun i ↦ .idx (p i))) :
    Act E (fun i ↦ .vec (p i) fun j ↦ .mask ((H i).pieces j)) :=
  Program.mapAct unit (hA.pair (hs.pair hp)) fun _ h ↦ splitProgram H h.fst h.snd.fst h.snd.snd

end GroupOptimization.TrimodularIP.Toolkit
