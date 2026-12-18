import GroupOptimization.LP.Exchange

/-!
# Correctness of the perturbed objective

The maximizers of the secondary LP maximize the given objective.
All of them have the same row readings, even if the feasible polyhedron
contains a line. No calculation of a vertex denominator is needed.
-/

namespace GroupOptimization.LP

open Circuits Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {c : Fin n → ℤ}
variable {x y : Fin n → ℝ} {l : List (Term (Slot m n))} {t : Term (Slot m n)}

/-- First endpoint optimality bounds the price of each primitive direction. -/
theorem no_gain (hx : Maximal A b (perturb A c) x) (hy : y ∈ poly A b)
    (h : Decomposes (columns (frame A c)) (lift A c y - lift A c x) l) (ht : t ∈ l) :
    price (radix A c) (realVec t.dir) ≤ 0 := by
  obtain ⟨d, hd, hf, _⟩ := exchange hx.1 hy h ht
  have hh := hx.2 _ hf
  rw [price_eq, price_eq, map_add, hd, map_add, Term.value, map_smul, smul_eq_mul] at hh
  exact nonpos_of_mul_nonpos_right (by linarith :
    t.weight * price (radix A c) (realVec t.dir) ≤ 0) (h.terms _ ht).1

/-- Exchanging at both endpoints makes this inequality tight. -/
theorem no_change (hx : Maximal A b (perturb A c) x) (hy : Maximal A b (perturb A c) y)
    (h : Decomposes (columns (frame A c)) (lift A c y - lift A c x) l) (ht : t ∈ l) :
    price (radix A c) (realVec t.dir) = 0 := by
  obtain ⟨d, hd, _, hf⟩ := exchange hx.1 hy.1 h ht
  have hh := hy.2 _ hf
  rw [price_eq, price_eq, map_sub, hd, map_sub, Term.value, map_smul, smul_eq_mul] at hh
  refine le_antisymm (no_gain hx hy.1 h ht) ?_
  exact nonneg_of_mul_nonneg_right (by linarith :
    0 ≤ t.weight * price (radix A c) (realVec t.dir)) (h.terms _ ht).1

private theorem total_nonpos {ι : Type} (s : List (Term ι)) (i : ι)
    (h : ∀ t ∈ s, t.value i ≤ 0) : total s i ≤ 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [total_cons, Pi.add_apply]
    exact add_nonpos (h a List.mem_cons_self) (ih fun t ht ↦ h t (List.mem_cons_of_mem a ht))

theorem lifted (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) (x y : Fin n → ℝ) :
    ∃ l, Decomposes (columns (frame A c)) (lift A c y - lift A c x) l :=
  decomposition (stable_columns _) ⟨y - x, map_sub (lift A c) y x⟩

theorem maximize (hx : Maximal A b (perturb A c) x) : Maximal A b c x := by
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  obtain ⟨s, h⟩ := lifted A c x y
  have hp : total s mainSlot ≤ 0 := by
    apply total_nonpos
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (h.terms _ ht).1.le
      (primary_le A c (h.terms _ ht).2.1 (no_gain hx hy h ht))
  rw [h.sum, Pi.sub_apply, lift_main, lift_main] at hp
  exact sub_nonpos.mp hp

theorem separated (hx : Maximal A b (perturb A c) x) (hy : Maximal A b (perturb A c) y) :
    realMat A *ᵥ y = realMat A *ᵥ x := by
  obtain ⟨s, h⟩ := lifted A c x y
  ext i
  have zero (t) (ht : t ∈ s) : t.value (rowSlot i) = 0 := by
    rw [Term.value, Pi.smul_apply, rows_eq A c (h.terms _ ht).2.1 (no_change hx hy h ht), smul_zero]
  have all : total s (rowSlot i) = 0 := by
    clear h
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [total_cons, Pi.add_apply, zero a List.mem_cons_self, zero_add]
      exact ih fun t ht ↦ zero t (List.mem_cons_of_mem a ht)
  rw [h.sum, Pi.sub_apply, lift_row, lift_row] at all
  exact sub_eq_zero.mp all

end GroupOptimization.LP
