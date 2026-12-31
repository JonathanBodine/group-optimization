import GeneralDeltaChallenges.TerminalBranch
import GeneralDeltaIP.TerminalPivot.Results
import GeneralDeltaIP.GroupLaws.Basic

/-! # Relabelling the vertices of a drawing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

variable {N : Type}

theorem Simple.rename [Fintype V] {z : Bits V} (s : Simple z) (g : V → N) :
    Simple (collapse g z) := by
  rcases s with rfl|⟨a,b,rfl⟩
  · exact .inl (map_zero _)
  exact .inr ⟨g a,g b,collapse_pair _ _ _⟩

theorem rename_at [Fintype V] {g : V → N} (inj : Injective g) (z : Bits V) (a : V) :
    collapse g z (g a) = z a := by
  have eq : fiber g (g a) = {a} := by
    ext b
    exact inj.eq_iff
  simp [collapse_apply,eq]

theorem rename_inj [Fintype V] {g : V → N} (inj : Injective g) :
    Injective (collapse g) := by
  intro x y eq
  exact funext fun a ↦ by rw [← rename_at inj x a,eq,rename_at inj]

theorem rename_unused [Fintype V] {g : V → N} {a : N}
    (h : ∀ b, g b ≠ a) (z : Bits V) : collapse g z a = 0 := by
  have eq : fiber g a = ∅ := Set.eq_empty_of_forall_notMem h
  simp [collapse_apply,eq]

theorem pair_chain (a b c : V) : pair a b + pair b c = pair a c := by
  unfold pair
  rw [← add_assoc,add_assoc _ (Pi.single b 1 : Bits V) (Pi.single b 1),twice,add_zero]

def older : M ⊕ V → M ⊕ (V ⊕ Unit) := Sum.map id Sum.inl

theorem older_inj : Injective (older (M := M) (V := V)) := by
  rintro (a|a) (b|b) <;> simp [older]

theorem older_misses (a : M ⊕ V) : older a ≠ .inr (.inr ()) := by
  cases a <;> simp [older]

theorem older_terminal [Fintype M] [Fintype V] (z : Bits M) :
    collapse older (terminal M V z) = terminal M (V ⊕ Unit) z := by
  funext x
  rcases x with i | (i|i)
  · exact rename_at older_inj _ (.inl i)
  · exact rename_at older_inj _ (.inr i)
  cases i
  exact rename_unused older_misses _

end GroupOptimization.GeneralDeltaIP.Terminal
