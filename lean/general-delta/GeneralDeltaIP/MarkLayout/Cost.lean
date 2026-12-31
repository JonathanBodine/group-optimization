import GeneralDeltaIP.MarkLayout.Basic

/-! # Common linear constraints on an exterior panel cannot increase distance -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {E G : Type} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]

/-- All three preimages acquire the same kernel. After subtracting it
we compare the two inputs intersected with the image of f. -/
theorem distance_comap (f : E →ₗ[ZMod 2] G) (T U : Submodule (ZMod 2) G) :
    distance (T.comap f) (U.comap f) ≤ distance T U := by
  have rank (P : Submodule (ZMod 2) G) :
      finrank (ZMod 2) ↥(P ⊓ LinearMap.range f) + finrank (ZMod 2) (LinearMap.ker f) =
        finrank (ZMod 2) (P.comap f) := by
    have le : LinearMap.ker f ≤ P.comap f := fun x hx ↦
      Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ P.zero_mem)
    have eq := finrank_map_add_finrank_inf_ker (P.comap f) f
    rw [Submodule.map_comap_eq,inf_eq_right.mpr le,inf_comm] at eq
    exact eq
  refine le_trans ?_ (distance_inf_le T U (LinearMap.range f))
  rw [distance,distance,← Submodule.comap_inf,← rank,← rank,← rank,
    show (T ⊓ LinearMap.range f) ⊓ (U ⊓ LinearMap.range f) =
      (T ⊓ U) ⊓ LinearMap.range f by rw [inf_inf_inf_comm,inf_idem]]
  omega

theorem assemblyCost : AssemblyCost := by
  intro ι _ n B D f g T U
  unfold assembly
  rw [inf_comm _ (T.comap _),inf_comm _ (U.comap _)]
  exact (distance_inf_le _ _ _).trans (distance_comap _ _ _)

end GroupOptimization.GeneralDeltaIP.Mark
