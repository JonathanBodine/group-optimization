module

public import GroupOptimization.Minimization.Machine

/-!
# Uniform polynomial bounds

The allowance B is a proof variable used to bound the bit lengths of replies already
obtained. It is never an input to the program. A time bound must work with B = 0
independently of the execution.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Machine

variable {Ω Ω' : Type*}

/-- All exponents in this file are outside the universal quantifiers over instances. -/
def Small (N : Ω → ℕ) (P : Ω → ℕ → Prop) (x : Ω → ℕ) : Prop :=
  ∃ d : ℕ, ∀ u B, P u B → x u ≤ (N u + B + 2)^d

/-- Ordinary polynomial dependence on the combinatorial parameter alone. -/
abbrev Time (N : Ω → ℕ) := Small N (fun _ _ ↦ True)

/-- Domain of a bounded iteration in a family of instances. -/
abbrev Steps (n : Ω → ℕ) := (u : Ω) × Fin (n u)

namespace Small

variable {N x y z n : Ω → ℕ} {P Q : Ω → ℕ → Prop}

theorem const (c : ℕ) : Small N P (fun _ ↦ c) :=
  ⟨c, fun u B _ ↦ le_trans (Nat.lt_two_pow_self (n := c)).le
    (Nat.pow_le_pow_left (by omega : 2 ≤ N u + B + 2) _)⟩

theorem base : Small N P N :=
  ⟨1, fun u B _ ↦ by simp; omega⟩

theorem budget (h : ∀ u B, P u B → x u ≤ B) : Small N P x :=
  ⟨1, fun u B hu ↦ by rw [pow_one]; specialize h u B hu; omega⟩

theorem mono (h : Small N P y) (le : ∀ u, x u ≤ y u) : Small N P x := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun u B hu ↦ (le u).trans (hd u B hu)⟩

theorem restrict (h : Small N P x) (h' : ∀ u B, Q u B → P u B) : Small N Q x := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun u B hu ↦ hd u B (h' u B hu)⟩

theorem of_time (h : Time N x) : Small N P x :=
  h.restrict fun _ _ _ ↦ trivial

theorem pull (h : Small N P x) (π : Ω' → Ω) :
    Small (fun u ↦ N (π u)) (fun u ↦ P (π u)) (fun u ↦ x (π u)) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun u B ↦ hd (π u) B⟩

theorem mul (hx : Small N P x) (hy : Small N P y) : Small N P (fun u ↦ x u * y u) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  exact ⟨d + e, fun u B h ↦ by
    rw [pow_add]
    exact Nat.mul_le_mul (hd u B h) (he u B h)⟩

theorem pow (h : Small N P x) (k : ℕ) : Small N P (fun u ↦ x u ^ k) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d*k, fun u B hu ↦ by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hd u B hu) k⟩

theorem add (hx : Small N P x) (hy : Small N P y) : Small N P (fun u ↦ x u + y u) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  refine ⟨max d e + 1, fun u B h ↦ ?_⟩
  have h2 : 2 ≤ N u + B + 2 := by omega
  have a := (hd u B h).trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have b := (he u B h).trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  rw [pow_succ]
  exact (Nat.add_le_add a b).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h2)

theorem max (hx : Small N P x) (hy : Small N P y) :
    Small N P (fun u ↦ max (x u) (y u)) :=
  (hx.add hy).mono fun _ ↦ by omega

theorem sum {f : ∀ u, Fin (n u) → ℕ}
    (hf : Small (fun i : Steps n ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ f i.1 i.2))
    (hn : Small N P n) : Small N P (fun u ↦ ∑ i, f u i) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hn
  refine ⟨e + d, fun u B h ↦ ?_⟩
  calc
    _ ≤ ∑ _i : Fin (n u), (N u + B + 2)^d := by
      exact Finset.sum_le_sum fun i _ ↦ hd ⟨u, i⟩ B h
    _ = n u * (N u + B + 2)^d := by simp
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (he u B h)

theorem sup {f : ∀ u, Fin (n u) → ℕ}
    (hf : Small (fun i : Steps n ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ f i.1 i.2)) :
    Small N P (fun u ↦ Finset.univ.sup (f u)) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, fun u B h ↦ Finset.sup_le fun i _ ↦ hd ⟨u, i⟩ B h⟩

end Small

/-- Extract an ordinary polynomial dominating all runs without any restriction on answers. -/
theorem Time.bound {N x : Ω → ℕ} (h : Time N x) : ∃ d : ℕ, ∀ u, x u ≤ (N u + 2)^d := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun u ↦ by simpa using hd u 0 trivial⟩

end GroupOptimization.GroupSFM.Machine
