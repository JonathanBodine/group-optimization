import GroupOptimization.Recognition.Tree
import GroupOptimization.Recognition.StreamProgram

/-!
# Bounded execution of the tree parser
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Recognition StarRefinement

variable {Ω : Type*} {E : Env Ω} {x : Ω → List ℤ}

theorem afterBagData (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .tokens (afterBags (x u))) :=
  (hx.listDrop (const E 3)).streamRest (read := readBag) (record := Bag.encode)
    (hx.readCount (one E)) (fun h ↦ h.readBagSize)

theorem readTreeData (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .signedTree (tree (x u))) := by
  have hb := (hx.listDrop (const E 3)).streamBatch (read := readBag) (record := Bag.encode)
    (enc := Value.signedBag) (hx.readCount (one E)) (fun h ↦ h.readBagSize)
    (fun h ↦ h.readBagData)
  have hl := hx.afterBagData.streamBatch (read := readLink) (record := Link.encode)
    (enc := Value.signedLink) (hx.readCount (const E 2)) (fun h ↦ h.readLinkSize)
    (fun h ↦ h.readLinkData)
  exact hb.both hl

theorem afterTreeData (hx : SP E (fun u ↦ .tokens (x u))) :
    SP E (fun u ↦ .tokens (afterTree (x u))) :=
  hx.afterBagData.streamRest (read := readLink) (record := Link.encode)
    (hx.readCount (const E 2)) (fun h ↦ h.readLinkSize)

end GroupOptimization.GroupSFM.Machine.Run
