import GeneralDeltaIP.CliqueTogether.Graph

/-! # Simultaneous nonzero readings in a component

Elementary words using the first reading span the whole component.
Consequently the second reading must be nonzero on one of them.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Replication

theorem together : Together := by
  rintro E _ A S comp f g ⟨x,hx,nx⟩ ⟨y,hy,ny⟩
  by_contra fail
  let B := (Pair.onSet A S).map (Joint.attach f)
  have le : Submodule.span (ZMod 2) (carrying B {none}) ≤
      LinearMap.ker (g.comp (read (ZMod 2) some)) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨elem,nz⟩ := Joint.detach hz
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ fail ⟨_,elem,nz,ne⟩)
  exact ny (LinearMap.mem_ker.mp (le (Joint.covers comp hx nx y hy)))

end GroupOptimization.GeneralDeltaIP.Clique
