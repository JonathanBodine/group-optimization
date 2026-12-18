import GroupOptimization.Recognition.Tokens
import GroupOptimization.Tape.Slices
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse

/-!
# Charging the token readers

Each bounded index is converted from its rational register by an
explicit scan. Array lookups are preceded by the appropriate length
test regardless of the validity of the payload.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Recognition

variable {Ω : Type*} {E : Env Ω} {x : Ω → List ℤ} {r e i : Ω → ℕ}

theorem readToken (hx : SP E (fun u ↦ .tokens (x u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .rat (token (x u) (i u))) :=
  hx.listAt (a := fun _ ↦ 0) hi ((zeroQ E).congr fun _ ↦ by simp)

theorem readName (hx : SP E (fun u ↦ .tokens (x u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .rat (name (x u) (i u))) :=
  (hx.readToken hi).absQ.congr fun _ ↦ by simp [name]

theorem readCount (hx : SP E (fun u ↦ .tokens (x u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .idx (count (x u) (i u))) := by
  have h : SP E (fun u ↦ .rat (count (x u) (i u))) :=
    ((hx.readName hi).minQ hx.len.castQ).congr fun _ ↦ by simp [count]
  exact h.boundedIndex hx.len fun _ ↦ min_le_right _ _

theorem readNames (hx : SP E (fun u ↦ .tokens (x u))) (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .slotIDs (names (e u) (x u))) :=
  he.vector fun _ l hi ↦ (hx.pull l).readName hi

theorem readSigns (hx : SP E (fun u ↦ .tokens (x u))) (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .vec (e u) fun i ↦ .bit (signs (e u) (x u) i)) :=
  he.vec fun D l hi ↦ (((hx.pull l).readToken hi).eqQ (oneQ D)).iff
    fun _ ↦ by simp

theorem readMatrixZ (hx : SP E (fun u ↦ .tokens (x u)))
    (hr : SP E (fun u ↦ .idx (r u))) (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .mat ((readMatrix (r u) (e u) (x u)).map Int.cast)) := by
  refine hr.vec fun _ l hi ↦ (he.pull l).vector fun _ k hj ↦ ?_
  exact (hx.pull (k.trans l)).readToken (((hi.mul (he.pull l)).pull k).add hj)

end GroupOptimization.GroupSFM.Machine.Run
