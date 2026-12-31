import GeneralDeltaIP.ValueSearch.Bisection
import GeneralDeltaIP.Penalty.Bounds

/-! # Exact integer values from a lower bound oracle -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

theorem bestRun_length (test : ℤ → Bool) (c : Fin N → ℤ) :
    (bestRun test c).2.length ≤ (2 * (norm c).natAbs).size + 1 := by
  unfold bestRun
  dsimp only
  split
  · simp
  · exact Nat.succ_le_succ (valueSteps_length _ _ _ _)

theorem bestRun_mem (test : ℤ → Bool) (c : Fin N → ℤ) (V : ℤ)
    (hv : V ∈ (bestRun test c).2) : -norm c ≤ V ∧ V ≤ norm c + 1 := by
  have hn := norm_nonneg c
  unfold bestRun at hv
  dsimp only at hv
  split at hv
  · simp at hv
    omega
  · simp only [List.mem_cons] at hv
    rcases hv with he | hv
    · omega
    · have := valueSteps_mem _ _ _ _ _ hv
      omega

private theorem enough_fuel (m : ℤ) :
    m + 1 - -m ≤ (2 : ℤ) ^ (2 * m.natAbs).size := by
  have h : 2 * m.natAbs < 2 ^ (2 * m.natAbs).size := Nat.size_le.mp le_rfl
  have hi : (2 : ℤ) * m.natAbs < 2 ^ (2 * m.natAbs).size := by exact_mod_cast h
  omega

variable (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (test : ℤ → Bool)
  (ht : ∀ V, test V = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)

include ht in
theorem bestValue_none : bestValue test c = none ↔ ¬ ∃ x, P.Exact I x := by
  suffices test (norm c + 1) = true ↔ ¬ ∃ x, P.Exact I x by
    simpa [bestValue, bestRun, apply_ite Prod.fst] using this
  constructor
  · intro hn
    rintro ⟨x,hx⟩
    have h := (ht _).mp hn x hx
    obtain ⟨he, hu⟩ := price_in I c x hx.1
    omega
  · exact fun hn => (ht _).mpr fun x hx => (hn ⟨x,hx⟩).elim

include ht in
theorem bestValue_some (v : ℤ) (hv : bestValue test c = some v) :
    (∀ x, P.Exact I x → v ≤ c ⬝ᵥ x) ∧ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ v := by
  have hl : test (-norm c) = true := by
    refine (ht _).mpr fun x hx => ?_
    exact (price_bdd I c x).trans_eq (price_in I c x hx.1).1
  unfold bestValue bestRun at hv
  dsimp only at hv
  split at hv
  · contradiction
  next hh =>
    have hn := norm_nonneg c
    have h := valueSteps_endpoints test _ _ _ (by omega) (enough_fuel (norm c)) hl hh
    dsimp only at h
    rw [Option.some.inj hv] at h
    refine ⟨(ht _).mp h.1, ?_⟩
    by_contra hn'
    refine h.2 ((ht _).mpr fun x hx => ?_)
    have : ¬ c ⬝ᵥ x ≤ v := fun hle => hn' ⟨x,hx,hle⟩
    omega

theorem valueSearch : ValueSearch :=
  fun P I c test ht => ⟨bestRun_length test c, bestValue_none P I c test ht,
    bestValue_some P I c test ht⟩

end GroupOptimization.GeneralDeltaIP.Gain
