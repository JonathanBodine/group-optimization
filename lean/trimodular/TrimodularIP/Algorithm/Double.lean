import TrimodularIP.Algorithm.Trial

/-!
# Doubling with an unknown weight bound, Theorem 3.6 Step 5
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n}
  {ℓ : Fin n → ℤ} {t : ℤ} {T : ℕ}

variable {test : UnitBox ι n → ℤ → ℕ → Bool} {R k : ℕ} {o : Option (Fin n → ℤ)}

/-- The trace itself does not need the unknown bound R. Index j starts at
one, with the first trial parameter equal to two. -/
structure Runs (test : UnitBox ι n → ℤ → ℕ → Bool) (X : UnitBox ι n) (ℓ : Fin n → ℤ)
    (k : ℕ) (o : Option (Fin n → ℤ)) : Prop where
  positive : 0 < k
  earlier : ∀ j, 0 < j → j < k → trial test ℓ X (2^j) = none
  final : trial test ℓ X (2^k) = some o

theorem Runs.unique (h : Runs test X ℓ k o) {j p} (g : Runs test X ℓ j p) :
    k = j ∧ o = p := by
  rcases lt_trichotomy k j with he|rfl|he
  · have hh := g.earlier k h.positive he
    rw [h.final] at hh
    contradiction
  · exact ⟨rfl,Option.some.inj (h.final.symm.trans g.final)⟩
  have hh := h.earlier j g.positive he
  rw [g.final] at hh
  contradiction

/-- A computable last trial, including boxes with zero or one row.
The value of the absolute mass witness does not enter the trial index. -/
theorem trial_at_row_bound (h : X.Admissible) (hq : GoodTest ℓ test)
    (hm : WeightOfChargedCircuits) :
    ∃ o, trial test ℓ X (2 ^ Nat.clog 2 (max 2 (Nat.card ι))) = some o := by
  obtain ⟨_,_,hr⟩ := hm
  exact trial_complete h hq hr (.inr ((le_max_right _ _).trans
    (Nat.le_pow_clog (show 1 < 2 by decide) _)))

theorem run_exists (h : X.Admissible) (hq : GoodTest ℓ test)
    (hm : WeightOfChargedCircuits) : ∃ k o, Runs test X ℓ k o := by
  have hh : ∃ k : ℕ, 0 < k ∧ ∃ o, trial test ℓ X (2^k) = some o :=
    ⟨Nat.clog 2 (max 2 (Nat.card ι)),Nat.clog_pos (by decide) (le_max_left 2 (Nat.card ι)),
     trial_at_row_bound h hq hm⟩
  obtain ⟨hk,o,ho⟩ := Nat.find_spec hh
  refine ⟨_,o,hk,fun j hj hj' ↦ ?_,ho⟩
  cases he : trial test ℓ X (2^j) with
  | none => rfl
  | some p => exact (Nat.find_min hh hj' ⟨hj,p,he⟩).elim

theorem Runs.bounds (h : X.Admissible) (hq : GoodTest ℓ test)
    (hR : 2 ≤ R) (hr : WeightBoundAt R) (g : Runs test X ℓ k o) :
    k ≤ Nat.clog 2 R ∧ ∀ j, 0 < j → j ≤ k → 2^j < 2*R := by
  have hb : k ≤ Nat.clog 2 R := by
    by_contra! ht
    have he := g.earlier _ (Nat.clog_pos (by decide) hR) ht
    obtain ⟨p,hp⟩ := trial_complete h hq hr (.inl (Nat.le_pow_clog (show 1 < 2 by decide) R))
    rw [he] at hp
    contradiction
  refine ⟨hb,fun j hj hj' ↦ ?_⟩
  cases j with
  | zero => omega
  | succ j =>
    have hp : 2^j < R := Nat.pow_lt_of_lt_clog (hj'.trans hb)
    rw [pow_succ]
    omega

/-- The mathematical optimizer of Theorem 3.6. A single threshold
procedure works at all trial bounds, also for all the changed boxes. -/
theorem optimize (h : X.Admissible) (ℓ : Fin n → ℤ)
    (hm : WeightOfChargedCircuits) :
    ∃ (test : UnitBox ι n → ℤ → ℕ → Bool) (k : ℕ) (o : Option (Fin n → ℤ)),
      GoodTest ℓ test ∧ Runs test X ℓ k o ∧ X.Optimum ℓ o ∧
      ∀ R, 2 ≤ R → WeightBoundAt R →
        k ≤ Nat.clog 2 R ∧ ∀ j, 0 < j → j ≤ k → 2^j < 2*R := by
  obtain ⟨test,hq⟩ := goodTest_exists (ι := ι) ℓ
  obtain ⟨k,o,hr⟩ := run_exists h hq hm
  exact ⟨test,k,o,hq,hr,trial_sound h hq hr.final,fun _ hR hw ↦ hr.bounds h hq hR hw⟩

end GroupOptimization.TrimodularIP.UnitBox
