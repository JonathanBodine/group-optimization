import GeneralDeltaChallenges.TerminalTip
import GeneralDeltaIP.TerminalBranch.Vertices

/-! # Moving a terminal to a fresh vertex

Renaming frees up the public label. Adding the edge back with coefficient
equal to that terminal bit restores the prescribed public vector.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal.NewTip

open Function Relations
open scoped Classical

variable {M V : Type}

def move (m : M) (x : M ⊕ V) : M ⊕ (V ⊕ Unit) :=
  if x = .inl m then .inr (.inr ()) else older x

theorem inj (m : M) : Injective (move (V := V) m) := by
  intro x y eq
  unfold move at eq
  split_ifs at eq with hx hy hy
  · exact hx.trans hy.symm
  · exact (older_misses _ eq.symm).elim
  · exact (older_misses _ eq).elim
  exact older_inj eq

theorem misses (m : M) (x : M ⊕ V) : move m x ≠ .inl m := by
  unfold move
  split
  · simp
  exact fun eq ↦ ‹x ≠ .inl m› (older_inj (show older x = older (.inl m) from eq))

def edge (m : M) : Bits (M ⊕ (V ⊕ Unit)) := pair (.inl m) (.inr (.inr ()))

theorem recover [Fintype M] [Fintype V] (m : M) (z : Bits (M ⊕ V)) (a : ZMod 2) :
    (collapse (move m) z + a • edge (V := V) m) (.inl m) = a := by
  simp [rename_unused (misses m),edge,pair]

theorem restore [Fintype M] [Fintype V] (m : M) (z : Bits M) :
    collapse (move m) (terminal M V z) + z m • edge m = terminal M (V ⊕ Unit) z := by
  funext x
  have read := rename_at (inj (V := V) m) (terminal M V z)
  rcases x with i | (i|i)
  · by_cases hi : i = m
    · subst i
      exact recover m (terminal M V z) (z m)
    have eq : move (V := V) m (.inl i) = .inl i := by simp [move,hi,older]
    rw [Pi.add_apply,← eq,read,eq]
    simp [edge,pair,hi,terminal]
  · have eq : move m (.inr i) = .inr (.inl i) := by simp [move,older]
    rw [Pi.add_apply,← eq,read,eq]
    simp [edge,pair,terminal]
  cases i
  have eq : move (V := V) m (.inl m) = .inr (.inr ()) := by simp [move]
  rw [Pi.add_apply,← eq,read,eq]
  simp [edge,pair,terminal,double_zero]

end GroupOptimization.GeneralDeltaIP.Terminal.NewTip
