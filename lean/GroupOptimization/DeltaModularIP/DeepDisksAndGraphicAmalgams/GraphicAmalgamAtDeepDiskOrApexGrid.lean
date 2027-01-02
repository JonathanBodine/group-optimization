import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.DeepDiskOrApexGridHelpers
import GroupOptimization.DeltaModularIP.Shared.Rings.Joins

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

/-- Theorem 9.10 (Graphic amalgam at a deep disk or an apex grid). With bounded
layer number and sufficient depth the dual is near an amalgam across the inside
and outside, with the primal alternative allowed for a deep disk only. -/
theorem graphicAmalgamAtDeepDiskOrApexGrid (k : ℕ) :
    ∃ n₀ b : ℕ, ∀ n ≥ n₀, ∀ {E : Type} [Fintype E] (V : BinarySpace E) (inside : Set E),
      layers V ≤ k →
      (DeepDisk V inside n → nearAmalgam (dual V) inside b ∨ nearAmalgam V inside b) ∧
      (ApexGrid V inside n → nearAmalgam (dual V) inside b) := by
  obtain ⟨N,b,disks⟩ := Shared.Rings.joins k
  obtain ⟨M,c,apex⟩ := Shared.Terrace.joins k
  refine ⟨max (2*N+2) (M+1),max b c,?_⟩
  intro n size E _ V inside few
  constructor
  · intro h
    have placed : Shared.Rings.Placed V inside N := graphicAmalgamAtDeepDiskOrApexGrid_aux_disk h (by omega)
    obtain ⟨Z,join,near|near⟩ := disks V inside placed few
    · exact .inl ⟨Z,join,near.trans (le_max_left _ _)⟩
    exact .inr ⟨Z,join,near.trans (le_max_left _ _)⟩
  intro h
  obtain ⟨m,rfl,placed⟩ := graphicAmalgamAtDeepDiskOrApexGrid_aux_apex h
  obtain ⟨Z,join,near⟩ := apex V inside placed (by omega) few
  exact ⟨Z,join,near.trans (le_max_right _ _)⟩

end GroupOptimization.DeltaModularIP.Disk
end
