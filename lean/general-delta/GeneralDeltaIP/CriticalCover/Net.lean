import GeneralDeltaIP.CutHeight.Metric
import GeneralDeltaChallenges.CriticalCover

/-!
# Finitely many representatives for all critical vertices

A maximal separated set covers all critical vertices. Its size is
controlled by applying the separation estimate to a subset of the
first forbidden size.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w u : H → ℝ}
variable [Fintype I] {r : ℝ}

def Spaced (D : CutSystem I V G) (S : H → Finset V) (w : H → ℝ)
    (r : ℝ) (A : Finset V) : Prop :=
  (∀ x ∈ A, D.Critical x) ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < cutDistance S w x y

theorem net (D : CutSystem I V G) (S : H → Finset V) (w : H → ℝ) (pos : 0 < r) :
    ∃ A : Finset V, D.Spaced S w r A ∧
      ∀ x, D.Critical x → ∃ y ∈ A, cutDistance S w x y ≤ r := by
  let F := univ.filter (D.Spaced S w r)
  have empty : ∅ ∈ F := by simp [F, Spaced]
  obtain ⟨A, ha, most⟩ := F.exists_max_image card ⟨_,empty⟩
  have good := (mem_filter.mp ha).2
  refine ⟨A,good,fun x hx ↦ ?_⟩
  by_contra! far
  have out : x ∉ A := fun he ↦ by simpa [dist_self, pos.not_gt] using far x he
  have extend : insert x A ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx
      exact good.1 _ h
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|h <;> rcases mem_insert.mp hz with rfl|k
    · exact (ne rfl).elim
    · exact far _ k
    · rw [dist_comm]
      exact far _ h
    exact good.2 _ h _ k ne
  have bad := most _ extend
  rw [card_insert_of_notMem out] at bad
  omega

theorem bounded {q : ℕ} {C : ℝ} {A : Finset V}
    (spacing : ∀ h : V → ℝ, D.Height h L → ∀ B : Finset V, (∀ x ∈ B, D.Critical x) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 4*((L : ℝ)+1) < |h x - h y|) → B.card ≤ 2*q)
    (height : ∀ B : Finset V, B.card ≤ 2*q+1 → ∃ h : V → ℝ, D.Height h L ∧
      ∀ x ∈ B, ∀ y ∈ B, cutDistance S w x y ≤ C * |h x - h y|)
    (pos : 0 < C) (sep : D.Spaced S w (C * (4*((L : ℝ)+1))) A) :
    A.card ≤ 2*q := by
  by_contra! large
  obtain ⟨B, sub, size⟩ := exists_subset_card_eq large
  obtain ⟨h,ok,far⟩ := height B size.le
  have few := spacing h ok B (fun _ hx ↦ sep.1 _ (sub hx)) (by
    intro x hx y hy ne
    exact (mul_lt_mul_iff_right₀ pos).mp
      ((sep.2 x (sub hx) y (sub hy) ne).trans_le (far x hx y hy)))
  omega

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem
