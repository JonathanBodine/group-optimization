import GeneralDeltaIP.UnitPeaks.Words
import GeneralDeltaIP.Mirror.Basic

/-! # Covering the pair graph by peaks and their reverses

Each arc raises the height by one. At zero height, the first link
on a path to ground supplies an outgoing arc on one of the two
orientations. From then on one can climb to a positive terminal.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

namespace Wiring.UnitLevels

variable {V : Type} {N A c : ℕ} {D : Wiring V N} {B : Finset (Fin N)} {p : V → ℝ}

private theorem first (level : D.UnitLevels B p) (core : D.Core B)
    {i : Fin N} {v w : V} (nv : D.rev v ≠ v) (zero : p v = 0) (edge : D.Goes i v w) :
    D.Arc v w := by
  have eq := level.2.2 i (core.outside edge nv)
  rw [edge.read level.1, zero, sub_zero] at eq
  exact ⟨nv, fun fix ↦ one_ne_zero (eq.symm.trans (level.1.zero fix)), i, edge⟩

private theorem start (level : D.UnitLevels B p) (core : D.Core B) (ground : D.Grounded A)
    {v : V} (nv : D.rev v ≠ v) (zero : p v = 0) :
    (∃ w, D.Arc v w) ∨ ∃ w, D.Arc (D.rev v) w := by
  obtain ⟨_, _, path⟩ := ground v
  cases path with
  | root fixed => exact (nv fixed).elim
  | @step _ _ w i link _ =>
    rcases link with step | step
    · exact Or.inl ⟨w, level.first core nv zero step⟩
    have back : D.Goes i (D.rev v) (D.rev w) := by
      rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      exact Or.inl ⟨(D.inv _).symm, (D.inv _).symm⟩
    have ne : D.rev (D.rev v) ≠ D.rev v := by rw [D.inv]; exact Ne.symm nv
    exact Or.inr ⟨_, level.first core ne (by rw [level.1, zero, neg_zero]) back⟩

variable [Fintype V]

private theorem climb (level : D.UnitLevels B p) (core : D.Core B)
    (bound : ∀ v, |p v| ≤ c) (k : ℕ) (v : V) (pos : 0 < p v) (le : (c : ℝ) ≤ p v + k) :
    ∃ x, D.Peak p x ∧ D.graph.Near univ k v x := by
  induction k generalizing v with
  | zero =>
    refine ⟨v, ⟨pos, fun w arc ↦ ?_⟩, 0, le_rfl, .here (mem_univ _)⟩
    have hi := (le_abs_self _).trans (bound w)
    push_cast at le
    linarith [level.rise core arc]
  | succ k ih =>
    by_cases out : ∃ w, D.Arc v w
    · obtain ⟨w, arc⟩ := out
      have up := level.rise core arc
      push_cast at le
      obtain ⟨x, peak, j, len, path⟩ := ih w (by linarith) (by linarith)
      exact ⟨x, peak, j+1, Nat.succ_le_succ len, .step (mem_univ _) (Or.inl arc) path⟩
    exact ⟨v, ⟨pos, fun w arc ↦ out ⟨w, arc⟩⟩, 0, Nat.zero_le _, .here (mem_univ _)⟩

theorem reach (level : D.UnitLevels B p) (core : D.Core B) (ground : D.Grounded A)
    (bound : ∀ v, |p v| ≤ c) (v : V) (nv : D.rev v ≠ v) :
    ∃ x, D.Peak p x ∧
      (D.graph.Near univ (c+1) v x ∨ D.graph.Near univ (c+1) (D.rev v) x) := by
  have step {u w} (zero : p u = 0) (arc : D.Arc u w) :
      ∃ x, D.Peak p x ∧ D.graph.Near univ (c+1) u x := by
    have eq := level.rise core arc
    obtain ⟨x, peak, j, len, path⟩ := level.climb core bound c w (by linarith) (by linarith)
    exact ⟨x, peak, j+1, Nat.succ_le_succ len, .step (mem_univ _) (Or.inl arc) path⟩
  have positive {u} (pos : 0 < p u) := level.climb core bound (c+1) u pos (by push_cast; linarith)
  rcases lt_trichotomy 0 (p v) with pos | zero | neg
  · obtain ⟨x, peak, path⟩ := positive pos
    exact ⟨x, peak, Or.inl path⟩
  · rcases level.start core ground nv zero.symm with ⟨w, arc⟩ | ⟨w, arc⟩
    · obtain ⟨x, peak, path⟩ := step zero.symm arc
      exact ⟨x, peak, Or.inl path⟩
    obtain ⟨x, peak, path⟩ := step (by rw [level.1, ← zero, neg_zero]) arc
    exact ⟨x, peak, Or.inr path⟩
  obtain ⟨x, peak, path⟩ := positive (u := D.rev v) (by rw [level.1]; linarith)
  exact ⟨x, peak, Or.inr path⟩

end Wiring.UnitLevels

theorem peakCover : PeakCover := by
  classical
  intro N c A V _ D B p core ground level bound size
  let X := D.peaks p
  refine ⟨X ∪ X.image D.rev, ?_, ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add size (card_image_le.trans size)).trans_eq
      (two_mul c).symm)
  intro v nv
  obtain ⟨x, peak, near⟩ := level.reach core ground bound v nv
  have mem : x ∈ X := mem_filter.mpr ⟨mem_univ _, peak⟩
  rcases near with path | path
  · exact ⟨x, mem_union_left _ mem, path⟩
  refine ⟨D.rev x, mem_union_right _ (mem_image_of_mem _ mem), ?_⟩
  have flip := path.flip (Mirror.Stable.univ _)
  change D.graph.Near univ (c+1) (D.rev (D.rev v)) (D.rev x) at flip
  rwa [D.inv] at flip

end GroupOptimization.GeneralDeltaIP.Gain
