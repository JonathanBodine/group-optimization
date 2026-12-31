import GeneralDeltaChallenges.GridBoundary
import GeneralDeltaIP.Trace.Basic

/-! # Coordinates for the obstruction to gluing two local words

Inside the direct sum of the two projections, the original space has
codimension equal to the order of the cut. Use coordinates on the image
of this direct sum in the ambient quotient by the original space.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.BoundarySplit

open Binary Module Replication

variable {K X Y : Type} [Field K]

def envelope (U : Submodule K (X ⊕ Y → K)) :=
  directSum (copies U Sum.inl) (copies U Sum.inr)

theorem le_envelope (U : Submodule K (X ⊕ Y → K)) : U ≤ envelope U :=
  fun x hx ↦ mem_directSum.mpr ⟨⟨x,hx,rfl⟩,x,hx,rfl⟩

theorem obstruction [Fintype X] [Fintype Y] (U : Submodule K (X ⊕ Y → K)) (t : ℕ)
    (ord : cutOrder U (Set.range Sum.inl) = t) :
    ∃ f : (X ⊕ Y → K) →ₗ[K] (Fin t → K),
      (∀ x ∈ envelope U, f x = 0 ↔ x ∈ U) ∧
      ∀ z, ∃ x ∈ envelope U, f x = z := by
  let P := (envelope U).map U.mkQ
  have rank : finrank K P = t := by
    have eq : (Set.range (Sum.inl : X → X ⊕ Y))ᶜ = Set.range Sum.inr := by
      ext i
      cases i <;> simp
    have total := cutOrder_add_finrank U (Set.range Sum.inl)
    rw [ord,eq,Trace.finrank_project_range,Trace.finrank_project_range,
      ← Binary.finrank_directSum] at total
    have dim := finrank_map_add_finrank_inf_ker (envelope U) U.mkQ
    rw [Submodule.ker_mkQ,inf_eq_right.mpr (le_envelope U)] at dim
    exact Nat.add_right_cancel (dim.trans total.symm)
  let e : P ≃ₗ[K] (Fin t → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [rank,finrank_pi,Fintype.card_fin])
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  refine ⟨g.comp U.mkQ,?_,?_⟩
  · intro x hx
    let y : P := ⟨U.mkQ x,⟨x,hx,rfl⟩⟩
    have val : g (U.mkQ x) = e y := DFunLike.congr_fun hg y
    rw [LinearMap.comp_apply,val,map_eq_zero_iff _ e.injective]
    exact (show y = 0 ↔ U.mkQ x = 0 from Subtype.ext_iff).trans
      (by rw [← LinearMap.mem_ker,Submodule.ker_mkQ])
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  obtain ⟨x,hx,h⟩ := y.property
  exact ⟨x,hx,by rw [LinearMap.comp_apply,h]; exact DFunLike.congr_fun hg y⟩

end GroupOptimization.GeneralDeltaIP.Grid.BoundarySplit
