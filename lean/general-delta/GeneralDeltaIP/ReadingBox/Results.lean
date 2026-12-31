import GeneralDeltaChallenges.ReadingBox

/-! # The minimum over signed readings and its physical support -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix
open Stable.Clause (Literal)
open Stable.Box (act atLit)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {I : Box N} {z : Fin N → ℤ}

theorem unit_dot (i : Literal (Fin m)) (x : Fin m → ℤ) :
    unit i ⬝ᵥ x = atLit x i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [unit, atLit, act, dotProduct, ite_mul]

private theorem minimum_cases (A : Matrix (Fin N) (Fin m) ℤ)
    (I : Box N) (z : Fin N → ℤ) (k : ℤ) (v : Fin m → ℤ) :
    minimum A I z k v = k ∨
      ∃ e, row A e = v ∧ minimum A I z k v = rhs I z e := by
  let S := univ.filter (fun e ↦ row A e = v)
  have mem : minimum A I z k v ∈ insert k (S.image (rhs I z)) :=
    min'_mem _ (insert_nonempty ..)
  rcases mem_insert.mp mem with h|h
  · exact Or.inl h
  obtain ⟨e, he, eq⟩ := mem_image.mp h
  exact Or.inr ⟨e, (mem_filter.mp he).2, eq.symm⟩

private theorem minimum_le {k : ℤ} {v : Fin m → ℤ} {e : Literal (Fin N)}
    (h : row A e = v) : minimum A I z k v ≤ rhs I z e :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))

theorem transferPacking : TransferPacking := by
  intro N m q A I z p r B dis odd
  refine p B dis fun i bal ↦ odd i ?_
  obtain ⟨c, hc⟩ := bal
  refine ⟨c, fun u v hu hv edge ↦ hc u v hu hv ⟨edge.1, ?_⟩⟩
  rcases minimum_cases A I z (2 * (N : ℤ)) (unit u + unit v) with h|⟨e, he, _⟩
  · exact (ne_of_lt edge.2 h).elim
  exact ⟨e, he⟩

private theorem contains_iff (x : Fin m → ℤ) :
    I.Contains (lift A z x) ↔ ∀ e, row A e ⬝ᵥ x ≤ rhs I z e := by
  have high (i : Fin N) : row A (i,true) ⬝ᵥ x = (A *ᵥ x) i := rfl
  have low (i : Fin N) : row A (i,false) ⬝ᵥ x = -(A *ᵥ x) i := by
    change -(A i) ⬝ᵥ x = -(A i ⬝ᵥ x)
    rw [neg_dotProduct]
  constructor
  · rintro h ⟨i,b⟩
    have hi := h i
    simp only [lift, Pi.add_apply] at hi
    cases b <;> simp [high, low, rhs] <;> omega
  intro h i
  have up := h (i,true)
  have lo := h (i,false)
  rw [high] at up
  rw [low] at lo
  simp [rhs, lift] at up lo ⊢
  omega

private theorem signed_bound (x : Fin m → ℤ) :
    (∀ i, |x i| ≤ (N : ℤ)) ↔ ∀ i, atLit x i ≤ (N : ℤ) := by
  constructor
  · rintro h ⟨i,b⟩
    have hi := abs_le.mp (h i)
    cases b <;> simp [atLit, act] <;> omega
  intro h i
  have up : x i ≤ N := h (i,true)
  have lo : -x i ≤ N := h (i,false)
  rw [abs_le]
  omega

private theorem le_minimum {x v : Fin m → ℤ} {k : ℤ}
    (rows : ∀ e, row A e ⬝ᵥ x ≤ rhs I z e) (cap : v ⬝ᵥ x ≤ k) :
    v ⬝ᵥ x ≤ minimum A I z k v := by
  rcases minimum_cases A I z k v with h|⟨e, rfl, h⟩
  · exact cap.trans_eq h.symm
  exact (rows e).trans_eq h.symm

theorem transferBounds : TransferBounds := by
  intro N m A I z simple x
  rw [contains_iff, signed_bound]
  constructor
  · rintro ⟨rows, cap⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e h
      simpa [h] using rows e
    · intro i
      rw [← unit_dot]
      exact le_minimum rows (by rw [unit_dot]; exact cap i)
    · intro i j _
      rw [← unit_dot, ← unit_dot, ← add_dotProduct]
      apply le_minimum rows
      rw [add_dotProduct, unit_dot, unit_dot, two_mul]
      exact add_le_add (cap i) (cap j)
  rintro ⟨zero, holds⟩
  have cap (i) : atLit x i ≤ N := (holds.1 i).trans ((system A I z).box i)
  refine ⟨fun e ↦ ?_, cap⟩
  rcases simple e with h|⟨i, h⟩|⟨i, j, ne, h⟩
  · rw [h, zero_dotProduct]
    exact zero e h
  · rw [h, unit_dot]
    exact (holds.1 i).trans (minimum_le h)
  rw [h, add_dotProduct, unit_dot, unit_dot]
  refine le_trans ?_ (minimum_le (k := 2 * (N : ℤ)) h)
  by_cases he : (system A I z).bound i j < 2 * (N : ℤ)
  · exact holds.2 i j ⟨ne, he⟩
  refine le_trans ?_ (le_of_not_gt he)
  rw [two_mul]
  exact add_le_add (cap i) (cap j)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
