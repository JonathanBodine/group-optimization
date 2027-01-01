import GeneralDeltaChallenges.AstraWalksAlternating
import GeneralDeltaIP.FlowEquality.WickMap
import GeneralDeltaIP.FlowEquality.WickSchur
import Mathlib.LinearAlgebra.Determinant

/-! # The Pfaffian on an ordered list of columns is alternating multilinear -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K I J G : Type} [Field K]

open Function

variable {U : Type} [AddCommGroup U] [Module K U] [DecidableEq I] [CharZero K]
  {B : U →ₗ[K] U →ₗ[K] K} {L : List I}

abbrev pairing (B : U →ₗ[K] U →ₗ[K] K) := fun x y ↦ B x y

omit [DecidableEq I] in
private theorem splitAt (nd : L.Nodup) {i : I} (hi : i ∈ L) :
    ∃ X Y, L = X ++ i :: Y ∧ i ∉ X ∧ i ∉ Y := by
  obtain ⟨X,Y,e⟩ := List.append_of_mem hi
  rw [e,List.nodup_append] at nd
  exact ⟨X,Y,e,fun h ↦ nd.2.2 i h i (by simp) rfl,(List.nodup_cons.mp nd.2.1).1⟩

omit [AddCommGroup U] in
private theorem update_list (v : I → U) {i : I} (x : U) (X Y : List I)
    (h : i ∉ X) (k : i ∉ Y) :
    (X ++ i :: Y).map (update v i x) = X.map v ++ x :: Y.map v := by
  have aux (Z : List I) (z : i ∉ Z) : Z.map (update v i x) = Z.map v := by
    refine List.map_congr_left ?_
    intro j m
    exact update_of_ne (show j ≠ i from fun e ↦ z (e ▸ m)) _ _
  simp [aux X h,aux Y k]

omit [DecidableEq I] in
theorem alternate (sk : Skew (pairing B)) (nd : L.Nodup) (all : ∀ i, i ∈ L) :
    ∃ F : U [⋀^I]→ₗ[K] K, ∀ v, F v = pf (pairing B) (L.map v) := by
  refine ⟨{ toFun := fun v ↦ pf (pairing B) (L.map v)
            map_update_add' := ?_
            map_update_smul' := ?_
            map_eq_zero_of_eq' := ?_ },fun _ ↦ rfl⟩
  · intro _ v i x y
    obtain ⟨X,Y,rfl,h,k⟩ := splitAt nd (all i)
    simp only [update_list v _ X Y h k,Wick.shift sk _ (X.map v) _]
    have e := linear B x y 1 (X.map v ++ Y.map v)
    simpa [mul_add] using congrArg (fun z ↦ (-1:K)^(X.map v).length * z) e
  · intro _ v i c x
    obtain ⟨X,Y,rfl,h,k⟩ := splitAt nd (all i)
    simp only [update_list v _ X Y h k,Wick.shift sk _ (X.map v) _,smul_eq_mul]
    have z : pf (pairing B) (0 :: (X.map v ++ Y.map v)) = 0 :=
      kill_span sk _ (Submodule.zero_mem _)
    have e := linear B 0 x c (X.map v ++ Y.map v)
    rw [zero_add,z,zero_add] at e
    rw [e,mul_left_comm]
    rfl
  · intro v i j e ne
    obtain ⟨X,Y,w,h,k⟩ := splitAt nd (all i)
    have mem := all j
    rw [w,List.mem_append,List.mem_cons] at mem
    have u : j ∈ X ++ Y := List.mem_append.mpr
      (mem.imp_right fun a ↦ a.resolve_left ne.symm)
    rw [w,List.map_append,List.map_cons,Wick.shift sk,e,repeat_zero sk]
    · simp
    rw [← List.map_append]
    exact List.mem_map_of_mem u

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
