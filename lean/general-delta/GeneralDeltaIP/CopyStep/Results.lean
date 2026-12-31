import GeneralDeltaChallenges.CopyStep

/-!
# Closure under arbitrary signed copies

Remove one repeated coordinate at a time. The remaining map still
hits every original column. Duplicate the chosen surviving copy at
the front and move that new copy back to the deleted position.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {P : Family} {N n h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem rename_bijective (rename : RenameClosed P) (fit : Fits P T)
    (π : Fin n → Fin N) (bij : Function.Bijective π) : Fits P (T.submatrix id π) := by
  have eq : n = N := by simpa using Fintype.card_congr (Equiv.ofBijective π bij)
  subst n
  exact rename T fit (Equiv.ofBijective π bij)

/-- Move a repeated coordinate to the front. Dropping it leaves a
surjection because a different coordinate has the same image. -/
private theorem drop_repeat (π : Fin (n+1) → Fin N) (onto : Function.Surjective π)
    (i j : Fin (n+1)) (same : π i = π j) (ne : i ≠ j) :
    ∃ (ρ : Fin n → Fin N) (k : Fin n) (e : Fin (n+1) ≃ Fin (n+1)),
      Function.Surjective ρ ∧ ρ ∘ Fin.cons k id ∘ e = π := by
  let e := Equiv.swap 0 i
  have ei : e 0 = i := Equiv.swap_apply_left _ _
  have nz : e.symm j ≠ 0 := fun h ↦ ne ((ei.symm.trans (congrArg e h.symm)).trans
    (e.apply_symm_apply j))
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq nz
  rw [Fin.zero_succAbove] at hk
  let ρ := fun a : Fin n ↦ π (e a.succ)
  have first : ρ k = π (e 0) := by
    unfold ρ
    rw [hk, e.apply_symm_apply, ei, same]
  refine ⟨ρ, k, e.symm, ?_, ?_⟩
  · intro t
    obtain ⟨a, rfl⟩ := onto t
    obtain ⟨b, rfl⟩ := e.surjective a
    cases b using Fin.cases with
    | zero => exact ⟨k, first⟩
    | succ b => exact ⟨b, rfl⟩
  funext a
  obtain ⟨b, rfl⟩ := e.surjective a
  simp only [Function.comp_apply, e.symm_apply_apply]
  cases b using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using first
  | succ b => rw [Fin.cons_succ]; rfl

theorem RenameClosed.copies (rename : RenameClosed P) (dup : DuplicateClosed P)
    (fit : Fits P T) (π : Fin n → Fin N) (onto : Function.Surjective π) :
    Fits P (T.submatrix id π) := by
  induction n with
  | zero => exact rename_bijective rename fit π ⟨fun i ↦ i.elim0, onto⟩
  | succ n ih =>
    by_cases inj : Function.Injective π
    · exact rename_bijective rename fit π ⟨inj, onto⟩
    obtain ⟨i, j, same, ne⟩ := Function.not_injective_iff.mp inj
    obtain ⟨ρ, k, e, surj, eq⟩ := drop_repeat π onto i j same ne
    rw [← eq]
    exact rename _ (dup _ (ih ρ surj) k) e

theorem copyStep : CopyStep := by
  intro P sign rename dup N h n T fit s unit π onto
  exact rename.copies dup (sign T fit s unit) π onto

end GroupOptimization.GeneralDeltaIP.Gain
