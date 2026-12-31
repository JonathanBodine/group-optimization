import GeneralDeltaIP.TerminalSqueeze.Basic

/-! # The enclosed columns span the whole space

The pivot disappears under projection. If the enclosed side failed to
span, its projected rank could therefore be at most three. Its image
would equal the boundary, which misses every enclosed vertex.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Binary

theorem squeeze : Squeeze := by
  intro K _ _ _ M V _ _ S Q H e p t h X U Z c strong short fan d enc apart
  let B := boundary X (S \ X) Q
  have right : whole (S \ X) Q ≤ H :=
    sup_le fan.pivot.public_le (Submodule.span_le.mpr fun _ hx ↦ Squeezing.inside enc hx)
  have gap : whole (S \ X) Q ≠ whole S Q := by
    intro eq
    rw [eq] at right
    exact fan.pivot.mem.2 (right (Near.member fan.pivot.mem.1))
  have rank : rk B = 3 := le_antisymm (Squeezing.upper fan d enc apart right)
    (strong X enc.sub gap)
  have full : lin X = whole S Q := by
    by_contra proper
    have dim := short X (S \ X) B ⟨enc.sub,rfl,rfl,rank,proper,gap⟩
    have one : rk (lin {e}) = 1 := finrank_span_singleton fan.pivot.nz
    have sub : lin {e} ≤ lin X ⊓ LinearMap.ker p := by
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      exact ⟨Submodule.subset_span (enc.outer fan.pivot.mem),LinearMap.mem_ker.mpr fan.pivot.zero⟩
    have lo : rk (lin {e}) ≤ rk (lin X ⊓ LinearMap.ker p) := Submodule.finrank_mono sub
    have sum : rk ((lin X).map p) + rk (lin X ⊓ LinearMap.ker p) = rk (lin X) :=
      finrank_map_add_finrank_inf_ker (lin X) p
    have inc : B ≤ (lin X).map p :=
      fun x hx ↦ ⟨x,hx.1,fan.pivot.fixes _ (right hx.2)⟩
    have eq := Submodule.eq_of_le_of_finrank_le inc
      (show rk ((lin X).map p) ≤ rk B by omega)
    obtain ⟨x,hx,v,hv,hit⟩ := enc.meets
    have mem : p x ∈ B := eq.ge ⟨x,Submodule.subset_span hx,rfl⟩
    exact Set.disjoint_left.mp (Squeezing.misses fan d enc apart mem.2) hit hv
  have eq : B = whole (S \ X) Q :=
    inf_eq_right.mpr (right.trans (fan.pivot.sub.trans full.ge))
  exact ⟨full,eq ▸ rank⟩

end GroupOptimization.GeneralDeltaIP.Terminal
