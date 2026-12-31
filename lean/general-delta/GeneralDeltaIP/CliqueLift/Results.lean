import GeneralDeltaIP.CliqueLift.Projection
import GeneralDeltaIP.Minors.Basic

/-! # Lifting iterated binary minors and their relabellings -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Cap Saturation Replication

namespace Lifting

variable {ι κ : Type} [e : Fintype ι]

theorem pin (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    ∃ M : Submodule ℚ (S → ℚ), rho M ≤ rho L ∧ modTwo M = sectionSpace (modTwo L) S := by
  obtain ⟨M,cap,eq⟩ := projection (dual L) S
  refine ⟨dual M,by rwa [rho_dual,← rho_dual L],?_⟩
  rw [modTwo_dual,eq,dual_project,modTwo_dual,dual_dual]

theorem minor [g : Fintype κ] (L : Submodule ℚ (ι → ℚ))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (h : Minor (modTwo L) V) :
    ∃ M : Submodule ℚ (κ → ℚ), rho M ≤ rho L ∧ modTwo M = V := by
  revert g
  induction h with
  | refl =>
    intro g
    obtain rfl := Subsingleton.elim g e
    exact ⟨L,le_rfl,rfl⟩
  | @project κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    obtain ⟨M,hm,rfl⟩ := ih
    obtain ⟨N,hn,eq⟩ := projection M S
    exact ⟨N,hn.trans hm,eq⟩
  | @sectionSpace κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    obtain ⟨M,hm,rfl⟩ := ih
    obtain ⟨N,hn,eq⟩ := pin M S
    exact ⟨N,hn.trans hm,eq⟩

end Lifting

theorem liftMinor : LiftMinor := by
  rintro ι κ _ _ L _ ⟨η,W,h,e,rfl⟩
  let := Fintype.ofEquiv κ e
  obtain ⟨M,cap,rfl⟩ := Lifting.minor L W h
  exact ⟨copies M e,(rho_copies e.surjective M).trans_le cap,modTwo_copies e.surjective M⟩

end GroupOptimization.GeneralDeltaIP.Clique
