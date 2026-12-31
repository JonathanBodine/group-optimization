import GeneralDeltaChallenges.OddWalks

/-! # Parity and length under walk operations -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Walk

variable {V : Type} {G : Graph V} {A B : Finset V} {a : V → ℤ}
  {x y z : V} {b c : Bool} {l n : ℕ}

theorem start (h : Walk G A a x y b l) : x ∈ A := by
  cases h with
  | nil hx => exact hx
  | step hx _ _ => exact hx

theorem finish (h : Walk G A a x y b l) : y ∈ A := by
  induction h with
  | nil hx => exact hx
  | step _ _ _ ih => exact ih

theorem mono (h : Walk G A a x y b l) (sub : A ⊆ B) : Walk G B a x y b l := by
  induction h with
  | nil hx => exact .nil (sub hx)
  | step hx e _ ih => exact .step (sub hx) e ih

theorem change (h : Walk G A a x y b l) (p : V → ℤ) : ∃ k, Walk G A p x y b k := by
  induction h with
  | nil hx => exact ⟨_, .nil hx⟩
  | step hx e _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .step hx e t⟩

theorem edge (a : V → ℤ) (hx : x ∈ A) (hy : y ∈ A) (e : G.adj x y) :
    Walk G A a x y true (length a x y) :=
  .step hx e (.nil hy)

theorem append (h : Walk G A a x y b l) (t : Walk G A a y z c n) :
    Walk G A a x z (b ^^ c) (l+n) := by
  induction h with
  | nil => simpa using t
  | @step x y u b l hx e _ ih =>
    rw [Nat.add_assoc, show (!b ^^ c) = !(b ^^ c) by cases b <;> cases c <;> rfl]
    exact .step hx e (ih t)

theorem reverse (h : Walk G A a x y b l) : Walk G A a y x b l := by
  induction h with
  | nil hx => exact .nil hx
  | @step x y z b l hx e t ih =>
    have eq : length a x y = length a y x := by rw [length, length, add_comm]
    rw [eq, Nat.add_comm, show (!b) = (b ^^ true) by cases b <;> rfl]
    exact ih.append (edge a t.start hx (G.sym e))

end GroupOptimization.GeneralDeltaIP.Stable.Walk
