import GeneralDeltaChallenges.CliqueFolded
import GeneralDeltaIP.CliqueSection.Basic
import GeneralDeltaIP.CliquePinClasses.Paths

/-! # Moving the public ends of a specified label to their representatives -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Function Relations Block

theorem foldWitness : FoldWitness := by
  intro E M _ n A P tag f q p r O model away
  refine ⟨model.sep,?_,?_⟩
  · intro x hx sub
    apply LinearMap.mem_ker.mp
    rw [model.classes.ker]
    exact ⟨x,Section.mem.mpr ⟨hx.1,sub⟩,rfl⟩
  intro e
  obtain ⟨w,a,b,word,pairing,left,right⟩ := model.pairs e
  obtain ⟨u,hu,fu⟩ := (model.classes.same _ _).mp left.symm
  obtain ⟨v,hv,fv⟩ := (model.classes.same _ _).mp right
  let z := u + w + v
  have value : f z = pair (r e.val.1) (r e.val.2) := by
    rw [show z = u + w + v from rfl,map_add,map_add,fu,pairing,fv,Pins.chain,Pins.chain]
  refine ⟨z,⟨A.add_mem (A.add_mem hu.1 word.1) hv.1,LinearMap.mem_ker.mpr ?_⟩,?_,value⟩
  · funext j
    change f z j = 0
    rw [value]
    by_contra nz
    rcases mem_pair.mp (show j.val ∈ support (pair (r e.val.1) (r e.val.2)) from nz) with h|h
    · exact away _ (h.1 ▸ j.property)
    exact away _ (h.1 ▸ j.property)
  · intro i hi
    rcases support_add (u+w) v hi with h|h
    · rcases support_add u w h with h|h
      · exact .inr ((Section.mem.mp hu).2 h)
      exact (word.2.2 h).1
    exact .inr ((Section.mem.mp hv).2 h)

end GroupOptimization.GeneralDeltaIP.Clique
