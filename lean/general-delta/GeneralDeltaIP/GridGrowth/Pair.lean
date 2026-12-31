import GeneralDeltaIP.GridGrowth.Basic
import GeneralDeltaIP.GridCapacity.Results

/-! # A new binary point or the sum of two basis columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth

theorem same_column (eq : hull U {i} = hull U {j}) (x : Bits E) (hx : x ∈ U) :
    x i = x j := by
  have go {a b : E} (mem : a ∈ hull U {b}) (zero : x b = 0) : x a = 0 := by
    apply (mem_hull U _ _).mp mem x
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun h ↦ (congrArg x
      (show h.val = b from h.property)).trans zero)⟩
  have f := go (eq.subset (sub_hull U {i} rfl))
  have g := go (eq.symm.subset (sub_hull U {j} rfl))
  exact (by decide : ∀ a b : ZMod 2, (b = 0 → a = 0) → (a = 0 → b = 0) → a = b) _ _ f g

theorem live_pair (ind : rk U J = J.ncard) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    j ∉ hull (center U {i}) ∅ := by
  rw [hull_center,Set.empty_union]
  have rk2 := Capacity.sub_ind ind (Set.insert_subset hj (Set.singleton_subset_iff.mpr hi))
  rw [Set.ncard_insert_of_notMem (show j ∉ ({i} : Set E) from ne.symm),Set.ncard_singleton] at rk2
  have rk1 := Capacity.sub_ind ind (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at rk1
  change rk U (insert j {i}) ≠ rk U {i}
  omega

theorem lift_sum (hp : Flat U P) (hi : i ∉ P) (hj : j ∉ P) (he : e ∈ P)
    (eq : ∀ x ∈ center U {i}, x j = x e) :
    ∀ x ∈ U, x e = x i + x j := by
  have off : i ∉ hull U P := fun h ↦ hi ((show hull U P = P from hp).subset h)
  rw [mem_hull] at off
  push Not at off
  obtain ⟨z,hz,nz⟩ := off
  have one : z i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have zero : z e = 0 := congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,he⟩
  have form (x : Bits E) (hx : x ∈ U) : x j - x i * z j = x e := by
    have pin : x - x i • z ∈ center U {i} := by
      refine ⟨U.sub_mem hx (U.smul_mem _ hz.1),LinearMap.mem_ker.mpr ?_⟩
      funext r
      have a : r.val = i := r.property
      simp [a,one]
    simpa [zero] using eq _ pin
  have oj : z j = 1 := by
    apply (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
    intro n
    apply hj
    refine hp.contains_hull (Set.singleton_subset_iff.mpr he) ?_
    rw [mem_hull]
    intro x hx
    have a : x e = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨e,rfl⟩
    simpa [n,a] using form _ hx.1
  intro x hx
  rw [← form _ hx,oj,mul_one]
  exact (by decide : ∀ a b : ZMod 2, b - a = a + b) _ _

end Growth

end GroupOptimization.GeneralDeltaIP.Grid
