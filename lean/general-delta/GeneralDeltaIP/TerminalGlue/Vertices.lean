import GeneralDeltaChallenges.TerminalGlue
import GeneralDeltaIP.TerminalBlock.Sketch

/-! # Identifying public vertices while keeping the remaining vertices separate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal.Gluing

open Function Relations

variable {M N V W : Type}

def right : M ⊕ V → M ⊕ (V ⊕ W) := Sum.map id Sum.inl

def left (f : N → M ⊕ V) : N ⊕ W → M ⊕ (V ⊕ W) :=
  Sum.elim (right ∘ f) (Sum.inr ∘ Sum.inr)

theorem right_inj : Injective (right (M := M) (V := V) (W := W)) := by
  rintro (a|a) (b|b) <;> simp [right]

theorem apart (x : M ⊕ V) (w : W) : right x ≠ .inr (.inr w) := by
  cases x <;> simp [right]

variable {f : N → M ⊕ V}

theorem left_inj (inj : Injective f) : Injective (left (W := W) f) := by
  rintro (a|a) (b|b) eq
  · exact congrArg Sum.inl (inj (right_inj eq))
  · exact (apart (f a) b eq).elim
  · exact (apart (f b) a eq.symm).elim
  exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj eq))

variable [Fintype M] [Fintype N] [Fintype V]

theorem include_eq (V : Type) (z : Bits M) :
    terminal M V z = collapse (Sum.inl : M → M ⊕ V) z := by
  funext x
  cases x with
  | inl m => exact (rename_at Sum.inl_injective z m).symm
  | inr v => exact (rename_unused (fun _ ↦ Sum.inl_ne_inr) z).symm

theorem right_terminal (z : Bits M) :
    collapse right (terminal M V z) = terminal M (V ⊕ W) z := by
  rw [include_eq,include_eq,← send_comp]
  rfl

variable [Fintype W]

theorem left_terminal (z : Bits N) :
    collapse (left f) (terminal N W z) = collapse right (collapse f z) := by
  rw [include_eq,← send_comp,← send_comp]
  rfl

theorem shared (inj : Injective f) {z : Bits (N ⊕ W)} {y : Bits (M ⊕ V)}
    (eq : collapse (left f) z = collapse right y) : support z ⊆ roots N W := by
  rintro (i|w) hi
  · exact ⟨i,rfl⟩
  apply (hi : z (.inr w) ≠ 0).elim
  rw [← rename_at (left_inj inj) z (.inr w),eq]
  exact rename_unused (fun x ↦ apart x w) y

end GroupOptimization.GeneralDeltaIP.Terminal.Gluing
