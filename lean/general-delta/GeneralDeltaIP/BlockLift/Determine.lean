import GeneralDeltaChallenges.BlockLift
import GeneralDeltaIP.BlockClear.Results

/-! # Reading old labels from a simplified shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {D I R X : Set ι} {A : Set R}

omit [Fintype ι] in
theorem Whole.compl (h : Whole p X) : Whole p Xᶜ :=
  fun _ _ he hi hj ↦ hi (h he.symm hj)

theorem Simplifies.rank (h : Simplifies U R) :
    finrank (ZMod 2) (project U R) = finrank (ZMod 2) U := by
  have hn : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) R) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hx'⟩
    rw [Submodule.mem_bot]
    funext i
    rcases h.cover i with hi | ⟨j,hj,he⟩
    · exact hi x hx
    exact (he x hx).trans (congrFun (LinearMap.mem_ker.mp hx') ⟨j,hj⟩)
  have he := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) R)
  rwa [hn,finrank_bot,add_zero] at he

theorem Determines.rank (h : Determines U A X) :
    finrank (ZMod 2) (project U X) ≤ finrank (ZMod 2) (project (project U R) A) := by
  let f := (restrictCoords (ZMod 2) A).comp (restrictCoords (ZMod 2) R)
  have hsub : U ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker (restrictCoords (ZMod 2) X) := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ h x hx ?_ i i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp hx') ⟨j,hj⟩
  have h₁ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) X)
  have h₂ := finrank_map_add_finrank_inf_ker U f
  have h₃ := Submodule.finrank_mono hsub
  rw [project,project,project,← Submodule.map_comp]
  change _ ≤ finrank (ZMod 2) (U.map f)
  omega

omit [Fintype ι] in
theorem Assigns.whole (h : Assigns U p A) :
    ∃ X, Whole p X ∧ Determines U A X ∧ Determines U Aᶜ Xᶜ := by
  let X := {i | Determines U A (fiber p (p i))}
  refine ⟨X,?_,?_,?_⟩
  · intro i j he hi
    change Determines U A (fiber p (p j))
    rw [← he]
    exact hi
  · intro x hx hx' i hi
    exact (show Determines U A (fiber p (p i)) from hi) x hx hx' i rfl
  intro x hx hx' i hi
  exact ((h (p i)).resolve_left hi) x hx hx' i rfl

end GroupOptimization.GeneralDeltaIP.Block
