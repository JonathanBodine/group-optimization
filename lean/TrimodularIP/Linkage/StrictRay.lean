import TrimodularIP.Linkage.MarkedCost

/-! # Extracting a strictly better ray on the full triple -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}


variable [Fintype τ]

theorem strictRay (h : LocalData D F γ I) (hn : NoTwo D I)
    (ht : (univ.image p).card = 3) (hu : Under D I p P) (hs : Selected D I p u P) :
    ∃ r, PositionRay D r ∧ footprint D I r = univ.image p ∧ P (realVec r) < P (∑ t, u t) := by
  by_contra! hno
  have hr (r) (hr : PositionRay D r) (hsub : footprint D I r ⊆ univ.image p) :
      (∑ t, if p t ∈ footprint D I r then P (u t) else 0) ≤ P (realVec r) := by
    by_cases he : footprint D I r = univ.image p
    · simpa [he,map_sum] using hno r hr he
    have hlt := card_lt_card (show footprint D I r ⊂ univ.image p from ⟨hsub,
      fun hh ↦ he (Subset.antisymm hsub hh)⟩)
    rcases (footprint D I r).eq_empty_or_nonempty with hz|hz
    · simp only [hz,notMem_empty,ite_false,sum_const_zero]
      exact hs.2.1 _ ((ray_fiber h hr (empty_subset _)).mpr hz)
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (footprint D I r).card = 1 by
      have := card_pos.mpr hz
      have := hn r hr
      omega)
    obtain ⟨t,_,rfl⟩ := mem_image.mp (hsub (hi ▸ mem_singleton_self _))
    simpa [hi,hs.1.distinct.eq_iff] using hs.2.2 t _ (lift_mem h ⟨hr,hi⟩)

  obtain ⟨x,hx,hlt⟩ := hu
  obtain ⟨m,r,w,hr',he,hb⟩ := rays_over h hx
  apply (hlt u hs.1.lifts).not_ge
  rw [← he,map_sum,map_sum]
  calc
    _ = ∑ t, (∑ l, if p t ∈ footprint D I (r l) then w l else 0) * P (u t) := by
      apply sum_congr rfl
      intro t _
      rw [hb _ (hs.1.inside t)]
      simp [bit]
    _ = ∑ l, w l * ∑ t, if p t ∈ footprint D I (r l) then P (u t) else 0 := by
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
      simp [ite_mul,mul_ite]
    _ ≤ _ := by
      apply sum_le_sum
      intro l _
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hr _ (hr' l).1 (hr' l).2.2) (hr' l).2.1.le

end GroupOptimization.TrimodularIP.Linkage
