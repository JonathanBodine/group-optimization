import GeneralDeltaChallenges.SwitchExposure
import GeneralDeltaIP.Binary.Projection

/-! # The rows on a spanning set of marked labels -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Binary Relations Function Module TableEdit TableCut
open scoped Classical

theorem freeRows : FreeRows := by
  rintro F V I _ _ _ T H p f ⟨_,_,_,eq⟩ even i
  have mem : entry f i ∈ Block.center T H := by
    rw [← eq]
    exact ⟨_,rfl⟩
  exact even _ mem.1

theorem rowsIndependent : RowsIndependent := by
  rintro F V I _ _ _ T H p f ⟨_,_,ident,eq⟩
  have inj : Injective f := by
    intro x y same
    funext i
    rw [← ident x i,← ident y i,same]
  constructor
  · rw [← eq,LinearMap.finrank_range_of_inj inj,finrank_pi]
  intro X spans
  let S : Set (F ⊕ V) := Sum.inr '' X
  let W := Block.center T H
  have ker : W ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) = ⊥ := by
    have dim := finrank_map_add_finrank_inf_ker W (restrictCoords (ZMod 2) S)
    change finrank (ZMod 2) (W.map (restrictCoords (ZMod 2) S)) = finrank (ZMod 2) W at spans
    rw [spans] at dim
    exact Submodule.finrank_eq_zero.mp (Nat.add_eq_left.mp dim)
  let r := (restrictCoords (ZMod 2) X).comp ((marks F V).comp f)
  refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
  have sum : (∑ j, c j • (Pi.single j 1 : Bits I)) = c := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have read : r c = 0 := by
    rw [← sum,map_sum]
    simp only [map_smul]
    exact zero
  have mem : f c ∈ W ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) := by
    refine ⟨eq.le (show f c ∈ LinearMap.range f from ⟨c,rfl⟩),LinearMap.mem_ker.mpr ?_⟩
    funext e
    obtain ⟨_,v,hv,rfl⟩ := e
    exact congrFun read ⟨v,hv⟩
  rw [ker,Submodule.mem_bot] at mem
  exact congrFun (inj (mem.trans (map_zero f).symm)) i

end GroupOptimization.GeneralDeltaIP.Switch
