import TrimodularIP.Reduction.SmallMatrix

/-!
# The 12 n² cutoff in Proposition 2.3 Step 2
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

variable {M : Matrix ι (Fin n) ℤ} {d : Fin n → ℤ} {i : Fin n}

theorem off_sum (i : Fin n) {g : Fin n → ℤ} {C : ℤ}
    (hb : ∀ j, j ≠ i → |g j| ≤ C) :
    (∑ j ∈ univ.erase i, |g j|) ≤ ((n:ℤ)-1) * C := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  calc
    _ ≤ ∑ _j ∈ univ.erase i, C :=
      sum_le_sum fun j hj ↦ hb j (mem_erase.mp hj).1
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
        Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one]

theorem pivot_bound {a : Fin n → ℤ} {p : ℤ} (hp : p = 2 ∨ p = 3) (hi : a i = 1)
    (ha : ∀ j, 0 ≤ a j ∧ a j < p)
    (hb : ∀ j, |(PrimeBasis.W p a i *ᵥ d) j| ≤ 6*(n:ℤ)) :
    |d i| ≤ 6*(n:ℤ)^2 ∧ ∀ j, j ≠ i → |d j| ≤ 6*(n:ℤ) := by
  simp only [PrimeBasis.action,Pi.add_apply] at hb
  have ho (j) (hj : j ≠ i) : |d j| ≤ 6*(n:ℤ) := by
    simpa [hj] using hb j
  refine ⟨?_,ho⟩
  have hs := hb i
  rw [Pi.single_eq_same,dotProduct,← sum_erase_add _ _ (mem_univ i),hi,one_mul] at hs
  let z := ∑ j ∈ univ.erase i, a j * d j
  have hz : |z| ≤ ((n:ℤ)-1) * ((p-1) * (6*n)) := by
    refine (abs_sum_le_sum_abs _ _).trans (off_sum i fun j hj ↦ ?_)
    rw [abs_mul,abs_of_nonneg (ha j).1]
    exact mul_le_mul (Int.le_sub_one_of_lt (ha j).2) (ho j hj) (abs_nonneg _) (by omega)
  have ht : p * |d i| ≤ 6*(n:ℤ) + ((n:ℤ)-1) * ((p-1) * (6*n)) := by
    rw [show p * |d i| = |p*d i| by rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ p)]]
    have hh : |p * d i - z| ≤ 6*(n:ℤ) := by
      rw [show p * d i - z = d i + (p*d i - (z + d i)) by ring]
      exact hs
    have he := (abs_add_le (p*d i - z) z).trans (add_le_add hh hz)
    rwa [sub_add_cancel] at he
  rcases hp with rfl|rfl <;> nlinarith [show 0 < (n:ℤ) by exact_mod_cast Nat.zero_lt_of_lt i.isLt]

theorem difference (hn : 1 ≤ n) (h : HasBlock M)
    (hd : ∀ i, |(M *ᵥ d) i| ≤ 6*(n:ℤ)) :
    (∑ j, |d j|) < 12*(n:ℤ)^2 := by
  obtain ⟨f,hf⟩ := h
  have hh : ∀ j, |(M.submatrix f id *ᵥ d) j| ≤ 6*(n:ℤ) := fun j ↦ hd (f j)
  rcases hf with he | ⟨p,a,i,hp,hi,ha,he⟩
  · rw [he,one_mulVec] at hh
    have hu := sum_le_sum (s := univ) fun j _ ↦ hh j
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hu
    exact lt_of_le_of_lt hu (by nlinarith [show 1 ≤ (n:ℤ) by exact_mod_cast hn])
  rw [he] at hh
  obtain ⟨ha,hb⟩ := pivot_bound hp hi ha hh
  rw [← sum_erase_add _ _ (mem_univ i)]
  exact lt_of_le_of_lt (add_le_add (off_sum i hb) ha)
    (by nlinarith [show 1 ≤ (n:ℤ) by exact_mod_cast hn])

end GroupOptimization.TrimodularIP.Short
