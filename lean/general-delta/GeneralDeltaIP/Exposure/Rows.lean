import GeneralDeltaChallenges.Exposure

/-! # Binary coefficients of the augmented chart

Each private coordinate reads one coefficient. The new triangle reads
the two residual coefficients and their sum. On a cleared word all
private terms disappear, including those at the exposed labels.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Exposure

open Matrix Binary

variable {κ : Type} {r : ℕ} {A : Matrix (Fin r) κ ℤ}
  {T : Matrix (Fin 2) κ ℤ} {J : Fin r → κ} {a : Fin 3 → κ}

def word (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ)
    (t : Fin r → ZMod 2) (x y : ZMod 2) : κ ⊕ Fin 3 → ZMod 2 :=
  Sum.elim (fun j => (∑ i, t i * (A i j : ZMod 2)) + (x * (T 0 j : ZMod 2) +
    y * (T 1 j : ZMod 2))) ![x, y, x + y]

private theorem word_eq (t : Fin r → ZMod 2) (v : Fin 2 → ZMod 2) :
    word A T t (v 0) (v 1) =
      ∑ i : Fin r ⊕ Fin 2, (Sum.elim t v i) •
        ((augmented A T).map (Int.castRingHom (ZMod 2))).row (finSumFinEquiv i) := by
  funext j
  rw [Fintype.sum_sum_type]
  cases j with
  | inl j => simp [word, Finset.sum_apply, Fin.sum_univ_two, augmented]
  | inr j =>
    fin_cases j <;> simp [word, Finset.sum_apply, Fin.sum_univ_two, augmented, triangle,
      Fin.ext_iff]

theorem mem_augmented {b : κ ⊕ Fin 3 → ZMod 2} :
    b ∈ Binary.rowSpace (augmented A T) ↔ ∃ t x y, word A T t x y = b := by
  rw [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨s, rfl⟩
    let t := fun i : Fin r => s (finSumFinEquiv (.inl i))
    let v := fun i : Fin 2 => s (finSumFinEquiv (.inr i))
    refine ⟨t, v 0, v 1, ?_⟩
    rw [word_eq t v, ← (finSumFinEquiv (m := r) (n := 2)).sum_comp]
    refine Finset.sum_congr rfl ?_
    rintro (i | i) _ <;> rfl
  · rintro ⟨t, x, y, rfl⟩
    let v : Fin 2 → ZMod 2 := ![x, y]
    refine ⟨Sum.elim t v ∘ finSumFinEquiv.symm, ?_⟩
    change _ = word A T t (v 0) (v 1)
    rw [word_eq t v, ← (finSumFinEquiv (m := r) (n := 2)).sum_comp]
    simp

theorem marker_triangle (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ) :
    Triangle (Binary.rowSpace (augmented A T)) Sum.inr := by
  refine ⟨Sum.inr_injective, ?_⟩
  intro x y z
  constructor
  · rintro ⟨b, hb, hx, hy, hz⟩
    obtain ⟨t, u, v, rfl⟩ := mem_augmented.mp hb
    rw [← hx, ← hy, ← hz]
    rfl
  · rintro rfl
    exact ⟨_, mem_augmented.mpr ⟨0, x, y, rfl⟩, rfl, rfl, rfl⟩

theorem zero_section (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ) (u : κ → ZMod 2) :
    Sum.elim u (0 : Fin 3 → ZMod 2) ∈ Binary.rowSpace (augmented A T) ↔
      u ∈ Binary.rowSpace A := by
  rw [mem_augmented, Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, x, y, ht⟩
    have hx : x = 0 := congrFun ht (.inr 0)
    have hy : y = 0 := congrFun ht (.inr 1)
    refine ⟨t, ?_⟩
    funext j
    simpa [word, hx, hy, Finset.sum_apply] using congrFun ht (.inl j)
  · rintro ⟨t, rfl⟩
    refine ⟨t, 0, 0, ?_⟩
    funext j
    cases j with
    | inl j => simp [word, Finset.sum_apply]
    | inr j => fin_cases j <;> simp [word]

end GroupOptimization.GeneralDeltaIP.Exposure
