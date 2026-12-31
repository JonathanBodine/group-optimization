import GeneralDeltaChallenges.Wiring

/-! # Anchors along a path to ground

An odd potential vanishes at a fixed literal. The magnitude of a
measurement is the potential difference in absolute value, regardless
of the direction in which the path traverses the link. Recording the
indices along the path gives the required anchor.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

namespace Wiring

variable {V : Type} {N k : ℕ} {D : Wiring V N} {p : V → ℝ} {u v : V} {i : Fin N}

@[simp] theorem rev_rev (D : Wiring V N) (v : V) : D.rev (D.rev v) = v := D.inv v

theorem Odd.zero (odd : D.Odd p) (h : D.rev v = v) : p v = 0 := by
  have eq := odd v
  rw [h] at eq
  linarith

theorem Goes.read (e : D.Goes i u v) (odd : D.Odd p) : D.read p i = p v - p u := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  rw [Wiring.read, odd, odd]
  abel

theorem Link.abs (e : D.Link i u v) (odd : D.Odd p) : |D.read p i| = |p v - p u| := by
  rcases e with f | f
  · rw [f.read odd]
  rw [f.read odd, abs_sub_comm]

private theorem anchor (path : D.Rooted k v) :
    ∃ S : Finset (Fin N), S.card ≤ k ∧
      ∀ p, D.Odd p → ∀ K : ℝ, 0 ≤ K → (∀ i ∈ S, |D.read p i| ≤ K) → |p v| ≤ k * K := by
  induction path with
  | root fixed =>
    exact ⟨∅, by simp, fun p odd K _ _ ↦ by simp [odd.zero fixed]⟩
  | @step k u v i link _ ih =>
    obtain ⟨S, size, bound⟩ := ih
    refine ⟨insert i S, (card_insert_le _ _).trans (Nat.succ_le_succ size), ?_⟩
    intro p odd K nn small
    have edge := small i (mem_insert_self ..)
    rw [link.abs odd] at edge
    have tail := bound p odd K nn (fun j hj ↦ small j (mem_insert_of_mem hj))
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have eq : p u = p v - (p v - p u) := by abel
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add tail edge)

end Wiring

theorem groundAnchors : GroundAnchors := by
  intro V N A D grounded v
  obtain ⟨k, le, path⟩ := grounded v
  obtain ⟨S, size, bound⟩ := Wiring.anchor path
  exact ⟨S, size.trans le, fun p odd K nn small ↦
    (bound p odd K nn small).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) nn)⟩

end GroupOptimization.GeneralDeltaIP.Gain
