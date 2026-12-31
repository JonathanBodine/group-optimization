import GeneralDeltaIP.Restore.Deficit
import GeneralDeltaIP.Port.Weak

/-! # Carrying the repaired comparison through all reverse steps -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {ι κ η : Type} {k : ℕ}
  {C R : Submodule (ZMod 2) (ι → ZMod 2)} {U : Submodule (ZMod 2) (κ → ZMod 2)}
  {V : Submodule (ZMod 2) (η → ZMod 2)}

theorem Covers.copies (h : Covers k C R) (π : κ → ι) :
    Covers k (Replication.copies C π) (Replication.copies R π) := by
  classical
  rintro f ⟨S,hs,hsupp⟩ hf
  have h' : SparseEquation k (f.comp (read (ZMod 2) π)) := by
    refine ⟨S.image π,Finset.card_image_le.trans hs,fun x hx ↦ hsupp _ ?_⟩
    exact fun i hi ↦ hx _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have hr := h _ h' (fun x hx ↦ hf (mem_copies.mpr ⟨x,hx,rfl⟩))
  rintro _ ⟨x,hx,rfl⟩
  exact hr hx

theorem Expansion.trans (h : Expansion C U) (h' : Expansion U V) : Expansion C V := by
  induction h' with
  | refl => exact h
  | read _ f ih => exact ih.read f
  | independent _ hp ih => exact ih.independent hp
  | edge _ hp hi j ih => exact ih.edge hp hi j
  | triangle _ hp ha hb ih => exact ih.triangle hp ha hb

/-- No further repair is necessary, even if a later triangle uses markers
from several previous expansions. -/
theorem Expansion.transport (h : Expansion C U) [Finite κ] (hr : Regular R)
    (hc : Covers 3 C R) :
    ∃ T, Regular T ∧ Covers 3 U T ∧ deficit U T ≤ deficit C R ∧ deficit T U ≤ deficit R C := by
  induction h with
  | refl => exact ⟨R,hr,hc,le_rfl,le_rfl⟩
  | read _ f ih =>
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,regular f ht,hc'.copies f,
      (deficit_map_le _ T _).trans hu,(deficit_map_le T _ _).trans hv⟩
  | independent _ hp ih =>
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,hp.directSum ht,hc'.directSum _,
      (deficit_directSum _ _ _).trans_le hu,(deficit_directSum _ _ _).trans_le hv⟩
  | @edge κ η _ _ _ _ _ hp i hi j ih =>
    let := Fintype.ofFinite κ
    let := Fintype.ofFinite η
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,hp.matching_edge ht i j,hc'.matching_edge hi j,
      (deficit_matching_le _ _ _ _ _).trans hu,(deficit_matching_le _ _ _ _ _).trans hv⟩
  | @triangle κ η _ _ _ _ _ hp a ha b hb ih =>
    let := Fintype.ofFinite κ
    let := Fintype.ofFinite η
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,hp.matching_triangle_of_covers ht hc' ha hb,hc'.matching_triangle ha hb,
      (deficit_matching_le _ _ _ _ _).trans hu,(deficit_matching_le _ _ _ _ _).trans hv⟩

end GroupOptimization.GeneralDeltaIP.Binary
