import GeneralDeltaIP.Separation.Clear

/-! # Either shore determines a cleared word

Two words agreeing on one shore differ by a private word on the other.
After clearing, that private word has zero readings on a coordinate basis.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Separation

open Replication Saturation

variable {X Y K : Type} [Field K] {p q : ℕ}

theorem cleared_injOn_inr (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (hi : Set.InjOn (read K I) (↑(left U))) :
    Set.InjOn (read K (Sum.inr : Y → X ⊕ Y)) (↑(cleared U I J)) := by
  intro u hu v hv he
  have hd := (cleared U I J).sub_mem hu hv
  let x := read K (Sum.inl : X → X ⊕ Y) (u - v)
  have hs : leftIn K X Y x = u - v := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact (sub_eq_zero.mpr (congrFun he j)).symm
  have hx : x ∈ left U := by
    change leftIn K X Y x ∈ U
    rw [hs]
    exact hd.1
  have h0 : read K I x = 0 :=
    funext fun i ↦ congrFun (LinearMap.mem_ker.mp hd.2) (.inl i)
  have hz : x = 0 := hi hx (left U).zero_mem (h0.trans (map_zero _).symm)
  apply sub_eq_zero.mp
  rw [← hs, hz, map_zero]

theorem cleared_injOn_inl (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (hj : Set.InjOn (read K J) (↑(right U))) :
    Set.InjOn (read K (Sum.inl : X → X ⊕ Y)) (↑(cleared U I J)) := by
  intro u hu v hv he
  have hd := (cleared U I J).sub_mem hu hv
  let y := read K (Sum.inr : Y → X ⊕ Y) (u - v)
  have hs : rightIn K X Y y = u - v := by
    funext i
    cases i with
    | inl j => exact (sub_eq_zero.mpr (congrFun he j)).symm
    | inr => rfl
  have hy : y ∈ right U := by
    change rightIn K X Y y ∈ U
    rw [hs]
    exact hd.1
  have h0 : read K J y = 0 :=
    funext fun i ↦ congrFun (LinearMap.mem_ker.mp hd.2) (.inr i)
  have hz : y = 0 := hj hy (right U).zero_mem (h0.trans (map_zero _).symm)
  apply sub_eq_zero.mp
  rw [← hs, hz, map_zero]

theorem injOn_inr (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (hI : OddChart.At (left L) I) :
    Set.InjOn (read (ZMod 2) (Sum.inr : Y → X ⊕ Y)) (↑(cleared (modTwo L) I J)) := by
  obtain ⟨_, _, _, _, _, hi⟩ := hI
  rw [h.1] at hi
  exact cleared_injOn_inr _ I J hi

theorem injOn_inl (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (hJ : OddChart.At (right L) J) :
    Set.InjOn (read (ZMod 2) (Sum.inl : X → X ⊕ Y)) (↑(cleared (modTwo L) I J)) := by
  obtain ⟨_, _, _, _, _, hj⟩ := hJ
  rw [h.2] at hj
  exact cleared_injOn_inl _ I J hj

end GroupOptimization.GeneralDeltaIP.Separation
