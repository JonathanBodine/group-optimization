import GeneralDeltaChallenges.PrunePattern
import GeneralDeltaIP.PrunePivot.Results
import GeneralDeltaIP.WingCost.Basic

/-! # One of two independent copies can be cleared at zero pairing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

variable [Fintype E] {T : Set E}

def Flexible (A : Matrix (Fin r) E ℤ) (x : Bits E) (W S : Set E) :=
  ∀ y ∈ center (Binary.rowSpace A) W,
    ∃ u, Set.EqOn (cocycle A u) 0 W ∧ pairing A x u = 0 ∧ Set.EqOn (cocycle A u) y S

theorem choose_flexible (x : Bits E)
    (separate : ∀ y ∈ center (Binary.rowSpace A) W,
      ∃ z ∈ center (Binary.rowSpace A) W, Set.EqOn z 0 S ∧ Set.EqOn z y T) :
    Flexible A x W S ∨ Flexible A x W T := by
  by_cases all : ∀ u, Set.EqOn (cocycle A u) 0 W → Set.EqOn (cocycle A u) 0 S →
      pairing A x u = 0
  · right
    intro y hy
    obtain ⟨z,hz,zero,same⟩ := separate _ hy
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hz
    obtain ⟨u,rfl⟩ := Triangular.mem_rowSpace_iff.mp mem
    exact ⟨u,fun _ h ↦ pin _ h,all _ (fun _ h ↦ pin _ h) zero,same⟩
  push Not at all
  obtain ⟨v,off,zero,hit⟩ := all
  left
  intro y hy
  obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hy
  obtain ⟨u,rfl⟩ := Triangular.mem_rowSpace_iff.mp mem
  by_cases h : pairing A x u = 0
  · exact ⟨u,fun _ hi ↦ pin _ hi,h,Set.eqOn_refl ..⟩
  have sum : cocycle A (u+v) = cocycle A u + cocycle A v := add_vecMul _ _ _
  refine ⟨u+v,?_,?_,?_⟩
  · intro i hi
    rw [sum,Pi.add_apply,pin i hi,off hi,zero_add]
  · rw [pairing_add_right]
    exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0) _ _ h hit
  intro i hi
  rw [sum,Pi.add_apply,zero hi,Pi.zero_apply,add_zero]

theorem Pivot.flex (h : Pivot A W D x t) (can : Flexible A x W S) {y : Bits E}
    (hy : y ∈ center (Binary.rowSpace A) W) (same : Set.EqOn y (cocycle A t) T)
    (sub : T ⊆ S) : ∃ v, Pivot A W D x v ∧ Set.EqOn (cocycle A v) 0 (D ∪ T) := by
  obtain ⟨hx,inside,apart,ne,dw,basis,pin,all⟩ := h
  obtain ⟨u,off,zero,agree⟩ := can y hy
  have sum : cocycle A (t+u) = cocycle A t + cocycle A u := add_vecMul _ _ _
  have still : Set.EqOn (cocycle A (t+u)) 0 D := by
    intro i hi
    rw [sum,Pi.add_apply,pin hi,off (dw hi),Pi.zero_apply,zero_add]
  refine ⟨t+u,⟨hx,inside,?_,?_,dw,basis,still,all⟩,still.union ?_⟩
  · intro i hi
    rw [sum,Pi.add_apply,apart i hi,off (inside hi),zero_add]
    rfl
  · rwa [pairing_add_right,zero,add_zero]
  intro i hi
  rw [sum,Pi.add_apply,agree (sub hi),same hi,CharTwo.add_self_eq_zero]
  rfl

end GroupOptimization.GeneralDeltaIP.Prune
