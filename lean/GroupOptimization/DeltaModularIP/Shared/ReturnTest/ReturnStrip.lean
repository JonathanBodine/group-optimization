import GroupOptimization.DeltaModularIP.Shared.Linkage.Prepare
import GroupOptimization.DeltaModularIP.Shared.ReturnTest.ReturnCutAndReturnPlace

/-! # Returning strip observations to the original exterior -/

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Exterior Strip
open scoped Classical

theorem stripTests :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair Transport Linkage Cylinder in
    open GroupOptimization.DeltaModularIP.Shared.Flag Device Compass WallGraph in
    ∀ s : ℕ, ∃ w : ℕ, ∀ {E I : Type} [Fintype E] {n k m e : ℕ},
      Prices k e m → ∀ (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
      (T : Relations.Rel E (Fin (n+1))), works a b p S T k m s w → experiments a b p S T s e := by
  intro s
  obtain ⟨w,prep⟩ := Linkage.prepare (s + (s+1))
  refine ⟨w,?_⟩
  intro E I _ n k m e price a b p S T h
  rcases h with fan | ⟨disk,ring⟩
  · refine Or.inl ⟨0,?_⟩
    intro D _ J _ q inj _ size C card
    have small : Fintype.card ↥(insert (0 : Fin (n+1)) C) ≤ s+1 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right card 1)
    obtain ⟨A,B,dis,off,get⟩ := fan q (merge 0 C) D inj size small
    obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo (merge 0 C) T) D A B q
      (Nat.add_le_add size small) dis off
    rw [← same]
    convert returnFan price T (merge 0 C) D A B P q inj off (get P sub cut) using 2
  · refine Or.inr ⟨disk,?_⟩
    intro D _ J _ q inj _ size l i bound v spec
    have small : Fintype.card (Fin (l+1)) ≤ s+1 := by
      rw [Fintype.card_fin]
      exact Nat.add_le_add_right bound 1
    obtain ⟨A,B,dis,off,get⟩ := ring q v D inj size small
    obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo v T) D A B q
      (Nat.add_le_add size small) dis off
    rw [← same]
    exact returnDisk price T i v D A B P q spec inj off (get P sub cut)

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

/-! # Reducing the wide cut to geometry alone -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem locate :
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder in
    open GroupOptimization.DeltaModularIP.Shared.Flag Device Compass WallGraph in
    Place → FindSite := locateOf stripTests

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

end
