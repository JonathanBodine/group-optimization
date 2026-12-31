import GeneralDeltaChallenges.Packing
import GeneralDeltaIP.Triangular.Active

/-! # Attainment and the zero criterion for fully cross-disjoint lists -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Binary

variable {ι : Type} [Fintype ι] {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}

private theorem full_lengths_bdd (A : Matrix (Fin r) ι ℤ) :
    BddAbove {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, FullList A x t} := by
  refine ⟨maxLength A, ?_⟩
  rintro _ ⟨_, _, h⟩
  exact h.toIsList.le_maxLength

theorem FullList.le_fullLength (h : FullList A x t) : k ≤ fullLength A :=
  le_csSup (full_lengths_bdd A) ⟨x, t, h⟩

theorem exists_longest_full (A : Matrix (Fin r) ι ℤ) :
    ∃ x : Fin (fullLength A) → ι → ZMod 2, ∃ t, FullList A x t := by
  have hn : {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, FullList A x t}.Nonempty :=
    ⟨0, Fin.elim0, Fin.elim0, ⟨by constructor <;> intro i <;> exact i.elim0,
      fun i => i.elim0⟩⟩
  exact Nat.sSup_mem hn (full_lengths_bdd A)

theorem fullLength_le_maxLength (A : Matrix (Fin r) ι ℤ) : fullLength A ≤ maxLength A := by
  obtain ⟨_, _, h⟩ := exists_longest_full A
  exact h.toIsList.le_maxLength

theorem exists_optimal_full (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = sigma U := by
  obtain ⟨r, A, hA⟩ := exists_lift U
  have hn : {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = m}.Nonempty :=
    ⟨_, r, A, hA, rfl⟩
  exact Nat.sInf_mem hn

theorem Lifts.sigma_le (h : Lifts A U) : sigma U ≤ fullLength A :=
  Nat.sInf_le (s := {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ fullLength A = m})
    ⟨r, A, h, rfl⟩

theorem sigma_le_tau (U : Submodule (ZMod 2) (ι → ZMod 2)) : sigma U ≤ tau U := by
  obtain ⟨_, A, h, he⟩ := exists_optimal U
  exact (h.sigma_le.trans (fullLength_le_maxLength A)).trans_eq he

theorem Lifts.exists_active (h : Lifts A U) (hn : ¬ Regular U) :
    ∃ x t, Active A x t := by
  by_contra h₀
  apply hn (h.regular_of_zero (maxLength_eq_zero_iff.mpr ?_))
  intro x hx t hd
  by_contra hp
  exact h₀ ⟨x, t, hx, hd, hp⟩

theorem sigma_eq_zero_iff : sigma U = 0 ↔ Regular U := by
  constructor
  · intro hz
    obtain ⟨_, A, h, he⟩ := exists_optimal_full U
    by_contra hn
    obtain ⟨x, t, ha⟩ := h.exists_active hn
    have hs : FullList A (fun _ : Fin 1 => x) (fun _ => t) :=
      ⟨⟨fun _ => ha.cycle, fun _ _ _ => ha.apart, fun _ => ha.nonzero,
        fun i j hij => by omega⟩, fun _ _ => ha.apart⟩
    exact Nat.not_succ_le_zero 0 (hs.le_fullLength.trans_eq (he.trans hz))
  · intro h
    exact Nat.eq_zero_of_le_zero ((sigma_le_tau U).trans_eq (tau_eq_zero_iff.mpr h))

end GroupOptimization.GeneralDeltaIP.Triangular
