module

public import GroupOptimization.Wall.Realization
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Bounded overlap on any surviving interval of rings

Bounded overlap for Theorem 1.3. The narrower square keeps a prefix of spokes.
Both endpoints of every projected walk are still nails in the wider
band. The host walk need not be simple.
-/

namespace GroupOptimization.Wall

open LinkageWall RootedWall GainGraphs WallAccess PackingTransversals Finset
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {w b n N m : ℕ}
  {C : CropWindow} {T : WallSubdivision D.digraph C.q} {H : Realization T}
  {W : InteriorWall D C.w} [AddCommGroup G]

public theorem access (hw : Represents C H W) (hc : Closing (D := D) T N) (wide : N ≤ C.w)
    (M : AddSubgroup G) (hm : M ≠ ⊤) : NailCycleAccess W M N := by
  intro X hx
  obtain ⟨Q,comp,hn,hg⟩ := hc X hx
  have inj : Function.Injective C.row := by
    intro r s he
    apply Fin.ext
    simpa [CropWindow.row] using congrArg Fin.val he
  obtain ⟨i,hi,hsub⟩ := (near_iff ..).mp hn (univ.image C.row)
    (by simpa [card_image_of_injective _ inj] using hx.trans_le wide)
  obtain ⟨r,_,rfl⟩ := mem_image.mp hi
  let j : Col C.w := ⟨0,by have := C.hw; omega⟩
  let s := Segment.split r j
  let a := step C s ⟨0,C.steps_pos s⟩
  let v : Nail C.w := ((r,j),false)
  have nail : W.nail v = T.branch a.val.1 := by
    rw [hw.nails]
    change T.branch (C.cropBranch v) = T.branch (C.vertex s 0)
    rw [C.first]
    rfl
  have inQ : W.nail v ∈ Q := by
    apply hsub
    exact ⟨_,_,a.property,rfl,rfl,by
      rw [nail,← (T.endpoints a.property).1]
      exact List.head_mem _⟩
  obtain ⟨Z,hZ,hg⟩ := hg M hm
  have mem := scc_mem comp inQ
  obtain ⟨ha,hb⟩ := (mem.2 Z.start).mp (hZ (cycle_start_mem Z))
  obtain ⟨P,hp,ht,hP⟩ := reach_iff_avoiding.mpr ha
  obtain ⟨R,hr,hu,hR⟩ := reach_iff_avoiding.mpr hb
  exact ⟨v,Z,fun _ h ↦ (scc_mem comp (hZ ((cycle_visit Z).mp h))).1,hg,P,R,hp,ht,hP,hr,hu,hR⟩

end GroupOptimization.Wall
