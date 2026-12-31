import GeneralDeltaIP.FiberCode.Step

/-! # Invariant and storage budget for the cutting loop

At time k we have either finished or stored exactly k words with
pairwise different gains. Only the words are kept between rounds.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM.Machine TrimodularIP.Margin

namespace Task

variable (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ)

def fuel (R M : ℕ) : ℕ := (2 * J.n * M + 1)^R + 1

def Answer := {b : Bool // b = true ↔ J.lower I c V}

def Pool (k : ℕ) :=
  {xs : List (Fin J.n → ℤ) // Oracles.Stored J.fiber I J.S c xs ∧ xs.length = k}

def Frame (k : ℕ) (v : Value) : Prop :=
  (∃ b : J.Answer I c V, v = .pair (.bit false) (.bit b.val)) ∨
  ∃ xs : J.Pool I c k, v = .pair (.bit true) (WordList.encode xs.val)

variable {J I c V} {k R M : ℕ} {v : Value}

theorem Frame.complete (h : J.Frame I c V (J.fuel R M) v) (g : J.Good R M) :
    ∃ b : J.Answer I c V, v = .pair (.bit false) (.bit b.val) := by
  rcases h with h | ⟨xs,_⟩
  · exact h
  have len := xs.property.1.length_le (P := J.fiber) (M := M) g.2.1
  have le := len.trans (Nat.pow_le_pow_right (by omega) g.1)
  rw [xs.property.2, fuel] at le
  omega

theorem Frame.space (h : J.Frame I c V k v) :
    size v ≤ k * (J.n + J.n + 1) + k + 6 := by
  rcases h with ⟨b,rfl⟩ | ⟨xs,rfl⟩
  · simp only [size, Value.words, Value.width]
    omega
  have hw : (WordList.encode xs.val).words = k * (J.n + J.n + 1) + k + 1 := by
    simp [WordList.encode,Value.integerMatrix,Value.integerVector,Value.words,xs.property.2]
  have hb : (WordList.encode xs.val).width ≤ 3 := by
    refine Value.list_width (enc := Value.integerVector) (xs := xs.val) fun x hx ↦ ?_
    refine Value.rats_width fun j ↦ ?_
    rcases (xs.property.1.1 x hx).1.1.binary j with he|he <;> rw [he] <;> decide
  simp only [size,Value.words,Value.width]
  omega

end Task
end GroupOptimization.GeneralDeltaIP.Gain
