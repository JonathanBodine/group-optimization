import GeneralDeltaIP.CliqueArrange.Roots
import GeneralDeltaIP.CliqueSpokes.Results
import GeneralDeltaIP.RouteTyped.Results

/-! # Routing the ordinary boundary and selected spoke types -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Signed Routing Relations Placing Function
open scoped Classical

theorem arrange : Arrange := by
  intro d m many
  obtain ⟨N,route⟩ := markRouting d m
  refine ⟨N,?_⟩
  intro E M _ _ k n X t f g R Y L size big vis full
  let T := sees X t f R
  let tag (h : Hub Y k) (v : M ⊕ E) := ∃ i, v = Sum.inr i ∧ Spoke X t f g R Y i h
  have sub (i : E) : T i ⊆ R := Set.inter_subset_right
  have markers : Markers (stars T) (Sum.inl '' R) tag := by
    rintro h _ ⟨i,rfl,spoke⟩
    have small := (moveSpoke X t f g R Y vis i h spoke).1
    exact ⟨by simp,(Set.ncard_le_ncard (adjacent T i)).trans (le_trans Set.ncard_image_le small)⟩
  obtain ⟨A,B,F,q,cut,sep,_,hits,all,chosen,inj,res⟩ :=
    route _ L _ tag size (by simpa using big) full (regular vis.small sub) markers
  choose j eq spoke using fun h : F ↦ (chosen h).1
  have equal : q = fun h ↦ Sum.inr (j h) := funext eq
  rw [equal] at res
  obtain ⟨r,L₀,model,root,ordinary,boundary,contact,spare⟩ :=
    roots many cut sep vis.small sub res
  let D := Sum.inl ⁻¹' A
  refine ⟨D,interior T A,A ∩ B,F,j,r,L₀,?_,inside cut sep,?_,border cut,boundary,?_,?_,?_,
    model,root,ordinary,spare⟩
  · refine le_trans (Set.ncard_le_ncard ?_) hits
    rintro i ⟨x,⟨_,hx⟩,inL⟩
    exact Set.not_disjoint_iff.mpr ⟨_,inL,hx⟩
  · intro i out
    exact not_not.mp (fun empty ↦ out (.inr empty))
  · intro i out h sp
    exact all h (.inr i) ⟨i,rfl,sp⟩ (fun hit ↦ out (.inl hit))
  · intro h
    refine ⟨?_,spoke h,contact h⟩
    rintro (inside|empty)
    · exact (chosen h).2 ((eq h).symm ▸ inside)
    exact empty ⟨_,contact h⟩
  intro a b same
  exact inj (by rw [eq,eq,same])

end GroupOptimization.GeneralDeltaIP.Clique
