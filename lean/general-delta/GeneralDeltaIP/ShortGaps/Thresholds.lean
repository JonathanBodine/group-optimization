import GeneralDeltaChallenges.ShortGaps
import GeneralDeltaIP.CutHeight.Order

/-!
# Place two safe thresholds around each representative

Quantitative separation on the representatives controls all critical
pairs. Overlapping windows can be kept as they are. Their endpoints
cut out a chain without any limiting argument.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable [Fintype I] {A : Finset V} {F : Finset (Finset V)} {R B C : ℝ}

def Windows (D : CutSystem I V G) (F : Finset (Finset V)) (h : V → ℝ) (r : ℝ) : Prop :=
  ∀ x, D.Critical x → ∃ s t : ℝ, above h s ∈ F ∧ above h t ∈ F ∧
    s ≤ h x ∧ h x < t ∧ t-s ≤ r

theorem barriers (F : Finset (Finset V)) (bot : ∅ ∈ F) (top : univ ∈ F)
    (all : ∀ X ∈ F, ∃ t, X = above h t ∧ D.Anchor X) : D.Barriers F := by
  refine ⟨bot, top, ?_, fun X hx ↦ (all X hx).choose_spec.2⟩
  intro X hx Y hy
  obtain ⟨s,rfl,_⟩ := all X hx
  obtain ⟨t,rfl,_⟩ := all Y hy
  exact (le_total t s).imp above_anti above_anti

theorem outer (safe : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ s ≤ t+B ∧ D.Anchor (above h s)) :
    (∃ t, (∅ : Finset V) = above h t ∧ D.Anchor ∅) ∧
    ∃ t, (univ : Finset V) = above h t ∧ D.Anchor univ := by
  obtain ⟨m,bot⟩ := (Set.finite_range h).bddBelow
  obtain ⟨M,top⟩ := (Set.finite_range h).bddAbove
  obtain ⟨s,hs,_,a⟩ := safe (M+1)
  obtain ⟨t,_,ht,b⟩ := safe (m-B)
  have empty : (∅ : Finset V) = above h s := by
    ext x
    have le := top (Set.mem_range_self x)
    simp [mem_above, show ¬s ≤ h x by linarith]
  have full : (univ : Finset V) = above h t := by
    ext x
    have le := bot (Set.mem_range_self x)
    simp [mem_above, show t ≤ h x by linarith]
  exact ⟨⟨s,empty,empty.symm ▸ a⟩,⟨t,full,full.symm ▸ b⟩⟩

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem
