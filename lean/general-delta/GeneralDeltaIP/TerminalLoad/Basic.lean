import GeneralDeltaChallenges.TerminalStage
import GeneralDeltaIP.CliqueComponents.Results
import GeneralDeltaIP.CliqueTogether.Results
import GeneralDeltaIP.Pair.Restrict

/-! # The markers of a coordinate component span its whole piece -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

theorem exactTrace : ExactTrace := exactTrace_of_together together

end GroupOptimization.GeneralDeltaIP.Clique

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem mem_piece {j : J} {x : Bits E} :
    x ∈ piece X c j ↔ x ∈ X ∧ support x ⊆ c ⁻¹' {j} := Pair.mem_onSet

theorem sum_pieces [Fintype J] (c : E → J) (x : Bits E) :
    (∑ j : J, (c ⁻¹' {j}).indicator x) = x := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single (c i)]
  · exact Set.indicator_of_mem (show i ∈ c ⁻¹' {c i} from rfl) x
  · intro j _ h
    exact Set.indicator_of_notMem (fun eq ↦ h (Eq.symm eq)) x
  simp

variable [Fintype E] [Fintype J]

theorem load_apply (X : Space E) (c : E → J) (w : Bits (Marker X c)) :
    load X c w = ∑ a, w a • a.2.val := by
  simp only [load,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

theorem load_single (X : Space E) (c : E → J) (a : Marker X c) :
    load X c (Pi.single a 1) = a.2.val := by
  rw [load_apply,Finset.sum_eq_single a]
  · rw [Pi.single_eq_same,one_smul]
  · exact fun _ _ h ↦ by rw [Pi.single_eq_of_ne h,zero_smul]
  simp

theorem load_range (split : Clique.Independent X c) : LinearMap.range (load X c) = X := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    rw [load_apply]
    exact X.sum_mem fun a _ ↦ X.smul_mem _ (mem_piece.mp a.2.property).1
  intro x hx
  rw [← sum_pieces c x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  let a : Marker X c := ⟨j,_,mem_piece.mpr ⟨split {j} x hx,Set.support_indicator_subset ..⟩⟩
  exact ⟨_,load_single X c a⟩

end GroupOptimization.GeneralDeltaIP.Terminal
