import TrimodularIP.Linkage.Incident

/-! # Choosing an incident edge conforming on the active positions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {v e : Fin n → ℝ}

def Moves (D : Matrix ι (Fin n) ℤ) (x e d : Fin n → ℝ) :=
  ∀ j, position D j x = 0 → 0 ≤ position D j d ∧
    (position D j e = 0 → position D j d = 0)

theorem incident (hx : Pivot D x i) (he : position D i e = 0)
    (hn : ∀ j, position D j x = 0 → 0 ≤ position D j e)
    (hp : P e < 0) :
    ∃ d, Incident D i x d ∧ Moves D x e d ∧ P d < 0 ∧
      ∃ j, position D j x = 0 ∧ position D j d = 1 := by
  let Z := {j | position D j x = 0}
  let A := insert i {j | position D j x = 0 ∧ position D j e = 0}
  let R : (Fin n → ℝ) →ₗ[ℝ] (Z → ℝ) :=
    LinearMap.pi fun j ↦ -position D j.val
  have hinj : ∀ z ∈ vanishing D A, R z = 0 → z = 0 := by
    intro z hz hr
    refine hx.2 z (fun j hj ↦ ?_) (hz i (Set.mem_insert _ _))
    exact neg_eq_zero.mp (congrFun hr (⟨j,hj⟩ : Z))
  have hm : e ∈ vanishing D A := by
    intro j hj
    rcases hj with rfl|hj
    · exact he
    exact hj.2
  have hf : R e ≤ 0 := fun j ↦ neg_nonpos.mpr (hn j.val j.property)
  obtain ⟨d,hd,hpd,hr,⟨j,hj⟩,hl⟩ := descending hinj ⟨e,hm,
    (show 0 < (-P) e from neg_pos.mpr hp),hf⟩
  refine ⟨d,⟨hx,hd i (Set.mem_insert _ _),?_⟩,?_,neg_pos.mp hpd,
    j.val,j.property,neg_injective hj⟩
  · intro y hy hz
    refine hl y ?_ fun k hk hd' ↦ hk ?_
    · intro k h
      rcases h with rfl|h
      · exact hy
      exact hz k h.1 (hd k (.inr h))
    change -position D k.val d = 0 at hd'
    exact neg_eq_zero.mpr (hz k.val k.property (neg_eq_zero.mp hd'))
  intro k hk
  exact ⟨neg_nonpos.mp (hr ⟨k,hk⟩),fun he ↦ hd k (.inr ⟨hk,he⟩)⟩

end GroupOptimization.TrimodularIP.Linkage
