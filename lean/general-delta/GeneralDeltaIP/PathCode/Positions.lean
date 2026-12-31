import GeneralDeltaChallenges.Subdivision
import GroupOptimization.RAM.Selection

/-! # The first, last, and consecutive occurrences of a label

Scan the labels to test the endpoints of each subdivided path. The
nonfinal occurrences, in increasing order, index the new columns.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N n : Ω → ℕ}
    {π : ∀ i, Fin (N i) → Fin (n i)} {e f : ∀ i, Fin (N i)}

theorem firstCode (index : SP E (fun i ↦ labels (π i)))
    (a : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (first (π i) (e i)))) := by
  have key := index.get (i := e) a
  refine (index.len.all (R := fun i x ↦ π i x = π i (e i) → e i ≤ x) ?_).iff fun _ ↦ Iff.rfl
  intro _ l x
  exact (((index.pull l).get (i := fun i ↦ i.2) x).eqFin (key.pull l)).imp
    (((a.pull l).le x).iff fun _ ↦ Iff.rfl)

theorem lastCode (index : SP E (fun i ↦ labels (π i)))
    (a : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (last (π i) (e i)))) := by
  have key := index.get (i := e) a
  refine (index.len.all (R := fun i x ↦ π i x = π i (e i) → x ≤ e i) ?_).iff fun _ ↦ Iff.rfl
  intro _ l x
  exact (((index.pull l).get (i := fun i ↦ i.2) x).eqFin (key.pull l)).imp
    ((x.le (a.pull l)).iff fun _ ↦ Iff.rfl)

theorem nextCode (index : SP E (fun i ↦ labels (π i)))
    (a : SP E (fun i ↦ .idx (e i).val)) (b : SP E (fun i ↦ .idx (f i).val)) :
    SP E (fun i ↦ .bit (decide (next (π i) (e i) (f i)))) := by
  have key := index.get (i := e) a
  have eq := key.eqFin (index.get (i := f) b)
  have least := index.len.all (R := fun i x ↦ π i x = π i (e i) → e i < x → f i ≤ x) ?_
  · exact (eq.conj ((a.lt b).conj least)).iff fun _ ↦ Iff.rfl
  intro _ l x
  have same := ((index.pull l).get (i := fun i ↦ i.2) x).eqFin (key.pull l)
  exact (same.imp (((a.pull l).lt x).imp ((b.pull l).le x))).iff fun _ ↦ Iff.rfl

theorem slotsCode (index : SP E (fun i ↦ labels (π i))) :
    SP E (fun i ↦ .indices fun j ↦ (slot (π i) j).val) := by
  have mask : SP E (fun i ↦ .mask (bridges (π i))) := by
    refine index.len.mask fun _ l j ↦ ?_
    exact (lastCode (index.pull l) j).neg.iff fun _ ↦ by simp [bridges]
  exact mask.orderedIndices (r := fun i ↦ (bridges (π i)).card) fun _ ↦ rfl

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path
