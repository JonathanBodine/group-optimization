import GeneralDeltaChallenges.TerminalEncode
import GeneralDeltaIP.Pair.Restrict

/-! # Columns of a linear map on prescribed labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem mem_only {x : Bits E} {S : Set E} : x ∈ only S ↔ support x ⊆ S :=
  Pair.mem_onSet.trans (and_iff_right Submodule.mem_top)

theorem only_span [Fintype E] (S : Set E) :
    only S = lin ((fun e ↦ (Pi.single e 1 : Bits E)) '' S) := by
  apply le_antisymm
  · intro x hx
    have sub := mem_only.mp hx
    have eq : x = ∑ e, x e • (Pi.single e 1 : Bits E) := by
      funext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [ne.symm]
      simp
    rw [eq]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    by_cases he : e ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e,he,rfl⟩)
    have zero : x e = 0 := by_contra fun nz ↦ he (sub nz)
    rw [zero,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply mem_only.mpr
  intro i hi
  by_cases eq : i = e
  · rwa [eq]
  exact False.elim (hi (Pi.single_eq_of_ne eq _))

theorem lin_columns [Fintype E] (m : Bits E →ₗ[ZMod 2] K) (S : Set E) :
    lin ((fun e ↦ m (Pi.single e 1)) '' S) = (only S).map m := by
  rw [only_span,lin,lin,Submodule.map_span,Set.image_image]

end GroupOptimization.GeneralDeltaIP.Terminal
