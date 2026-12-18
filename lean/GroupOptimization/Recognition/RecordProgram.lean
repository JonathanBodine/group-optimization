import GroupOptimization.Recognition.Records
import GroupOptimization.Recognition.DisplayProgram

/-!
# Reading bag and link payloads and computing their lengths

A length here is the length of the serialization of the parsed
record. A malformed record may have run off the end, in which
case the subsequent truncating drop returns the empty stream.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Recognition StarRefinement

variable {Ω : Type*} {E : Env Ω} {x : Ω → List ℤ} {e : Ω → ℕ}

theorem readBagData (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .signedBag (readBag (x u))) := by
  have hi := hx.readName (zero E)
  have he := hx.readCount (one E)
  have h := hx.listDrop (const E 2)
  have hs := h.listDrop he
  exact (hi.both he).both (((h.readNames he).both (hs.readSigns he)).both
    ((hs.listDrop he).readDisplayData he))

theorem readLinkData (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .signedLink (readLink (x u))) := by
  have hi := hx.readName (zero E)
  have hl := hx.readName (one E)
  have hr := hx.readName (const E 2)
  have h := (hx.listDrop (const E 4)).listTake (hx.readCount (const E 3))
  refine (hi.both (hl.both hr)).both (Q := fun _ _ ↦ True) ?_
  exact h.listMap (B := fun _ ↦ ℕ) (f := fun _ ↦ Int.natAbs)
    (d := fun _ i ↦ .rat i) fun _ _ hz ↦ hz.absQ.congr fun _ ↦ by simp

theorem readDisplaySize (hx : SP E (fun u ↦ .tokens (x u)))
    (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .idx (displayRecord (readDisplay (e u) (x u))).length) := by
  have hg := ((const E 2).add he).add he
  have hm := (const E 2).add ((hx.readCount (one E)).mul he)
  have hz := hx.readToken (zero E)
  have h := (hz.eqQ (oneQ E)).ite hg hm
  refine ((hz.eqQ (zeroQ E)).ite hg h).congr fun u ↦ ?_
  simp only [readDisplay, Int.cast_eq_zero, Int.cast_eq_one]
  split_ifs <;> simp only [displayRecord, List.length_append, IntegerTape.idArray,
    List.length_ofFn, TreePaths.entries, RationalSolve.length_rowMajor] <;> rfl

theorem readBagSize (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .idx (readBag (x u)).encode.length) := by
  have he := hx.readCount (one E)
  have h := ((hx.listDrop (const E 2)).listDrop he).listDrop he
  refine ((((const E 2).add he).add he).add (h.readDisplaySize he)).congr fun _ ↦ ?_
  rw [bag_size]
  rfl

theorem readLinkSize (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .idx (readLink (x u)).encode.length) := by
  exact ((const E 4).add hx.readLinkData.snd.len).congr fun _ ↦ by rw [link_size]

end GroupOptimization.GroupSFM.Machine.Run
