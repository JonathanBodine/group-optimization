import GeneralDeltaChallenges.Glue
import GeneralDeltaIP.Sum.Basic
import GeneralDeltaIP.Regularity.Closure

/-! # Pinning the appended coordinates and deleting markers -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {ι κ μ : Type}
variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
variable {a : μ → ι} {b : μ → κ}

theorem mem_matching {x : ι ⊕ κ → ZMod 2} :
    x ∈ matching U V a b ↔ x ∈ directSum U V ∧ ∀ k, x (.inl (a k)) = x (.inr (b k)) := by
  rw [matching,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,funext_iff]
  rfl

theorem Regular.glue (h : Regular (matching U V a b)) : Regular (Binary.glue U V a b) :=
  regular _ h

namespace Glue

/-- Append the values of a linear map, keeping all the original coordinates. -/
def withChecks (F : (ι → ZMod 2) →ₗ[ZMod 2] (μ → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι ⊕ μ → ZMod 2) :=
  (joinWords (ZMod 2) ι μ).comp (LinearMap.id.prod F)

/-- Imposing zero checks is a section of the graph followed by relabelling. -/
theorem regular_inf_ker [Fintype ι] [Fintype μ]
    (F : (ι → ZMod 2) →ₗ[ZMod 2] (μ → ZMod 2))
    (h : Regular (U.map (withChecks F))) : Regular (U ⊓ LinearMap.ker F) := by
  let S : Set (ι ⊕ μ) := Set.range Sum.inl
  let f : ι → S := fun i ↦ ⟨.inl i,i,rfl⟩
  suffices copies (sectionSpace (U.map (withChecks F)) S) f = U ⊓ LinearMap.ker F by
    rw [← this]
    exact regular f (h.sectionSpace S)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,hzero,rfl⟩ := mem_sectionSpace.mp hy
    refine ⟨hu,LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact congrFun hzero ⟨.inr j,by simp [S]⟩
  · rintro ⟨hx,hz⟩
    refine ⟨_,mem_sectionSpace.mpr ⟨_,⟨x,hx,rfl⟩,?_,rfl⟩,rfl⟩
    funext j
    rcases j with ⟨i | k,hj⟩
    · exact (hj ⟨i,rfl⟩).elim
    · exact congrFun (LinearMap.mem_ker.mp hz) k

end Glue

end GroupOptimization.GeneralDeltaIP.Binary
