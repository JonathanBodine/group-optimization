import GeneralDeltaIP.MosaicSpokes.Basic
import GeneralDeltaIP.Binary.CutOrder

/-! # A cell can contain few spokes if it contains few ordinary edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem cone_le (n : ℕ) :
    finrank (ZMod 2) (cone n) ≤ finrank (ZMod 2) (gradient n) + 1 := by
  have nul := Faces.nullity n
  have ord := (difference n).finrank_range_add_finrank_ker
  have ray := (rays n).finrank_range_add_finrank_ker
  unfold cone Grid.gradient
  rw [finrank_pi] at ord ray
  omega

theorem split_size (S : Set (I ⊕ J)) [Fintype I] [Fintype J] :
    S.ncard ≤ (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have sub : S ⊆ Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    rintro (i|j) h
    · exact .inl ⟨i,h,rfl⟩
    exact .inr ⟨j,h,rfl⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le))

theorem spokeBound : SpokeBound := by
  intro n S ord
  have total := split_size S
  have spoke := spoke_rank S
  have comp := ordinary_rank Sᶜ
  rw [Set.preimage_compl] at comp
  have compare := cone_le n
  have c := cutOrder_add_finrank (cone n) S
  have cap : finrank (ZMod 2) (project (cone n) S) +
      finrank (ZMod 2) (project (cone n) Sᶜ) ≤
       2 + (finrank (ZMod 2) (gradient n) + 1) := c.symm.le.trans (Nat.add_le_add ord compare)
  have g := cutOrder_add_finrank (gradient n) (Sum.inl ⁻¹' S)
  have bound : finrank (ZMod 2) (project (gradient n) (Sum.inl ⁻¹' S)) ≤
      (Sum.inl ⁻¹' S).ncard := by
    simpa only [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using
      (project (gradient n) (Sum.inl ⁻¹' S)).finrank_le
  omega

end GroupOptimization.GeneralDeltaIP.Mosaic
