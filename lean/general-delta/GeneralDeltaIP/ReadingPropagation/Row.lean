import GeneralDeltaChallenges.ReadingBuild

/-! # A usable signed reading solves one new coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Propagation

open Finset Matrix
open Stable.Box (act)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {a : State m N}
    {i : Fin m} {e : Fin N}

private theorem coefficient {v : Fin m → ℤ} (h : Simple v) (i : Fin m) :
    |v i| ≤ 1 := by
  rcases h with rfl|⟨u,rfl⟩|⟨u,v,ne,rfl⟩
  · simp
  · simp [unit, act]
    split_ifs <;> norm_num
  by_cases hu : i = u.1
  · simp [unit, act, hu, ne]
    split_ifs <;> norm_num
  simp [unit, act, hu]
  split_ifs <;> norm_num

private theorem other {v : Fin m → ℤ} (h : Simple v) (nz : v i ≠ 0) :
    ∃ j, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  rcases h with rfl|⟨u,rfl⟩|⟨u,v,_,rfl⟩
  · exact (nz rfl).elim
  · exact ⟨u.1, fun k _ ne ↦ by simp [unit, ne]⟩
  by_cases hi : i = u.1
  · subst i
    exact ⟨v.1, fun k hu hv ↦ by simp [unit, hu, hv]⟩
  have : i = v.1 := by
    by_contra ne
    exact nz (by simp [unit, hi, ne])
  subst i
  exact ⟨u.1, fun k hv hu ↦ by simp [unit, hu, hv]⟩

theorem unused (h : Sound A a) {k : Fin N} {j : Fin m} (out : j ∉ a.S) (nz : A k j ≠ 0)
    (e : Fin N) : (A * a.R) e k = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun t _ ↦ ?_
  have zero : a.R t k = 0 := by
    by_contra bad
    exact out (h.used t k bad j nz)
  rw [zero, mul_zero]

private theorem product {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x| * |y| ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx (abs_nonneg y)).trans (by simpa using hy)

theorem small (h : Sound A a) (simple : Simple (A e)) (ok : usable A a.S i e)
    (k : Fin N) : |update A a i e k| ≤ 1 := by
  rw [update, abs_mul]
  refine product (coefficient simple i) ?_
  by_cases eq : e = k
  · subst k
    simp [unused h ok.1 ok.2.1]
  rw [ite_eq_right eq, zero_sub, abs_neg]
  obtain ⟨j, only⟩ := other simple ok.2.1
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ j), abs_mul]
  · exact product (coefficient simple j) (h.small j k)
  intro t _ ne
  by_cases it : t = i
  · rw [it, h.free i ok.1, mul_zero]
  rw [only t it ne, zero_mul]

theorem solve (h : Sound A a) (simple : Simple (A e)) (ok : usable A a.S i e)
    (j : Fin m) : (∑ k, update A a i e k * A k j) = (1 : Matrix (Fin m) (Fin m) ℤ) i j := by
  have sign : A e i * A e i = 1 := by
    have lim := abs_le.mp (coefficient simple i)
    have split : A e i = 1 ∨ A e i = -1 := by have := ok.2.1; omega
    rcases split with eq|eq <;> rw [eq] <;> norm_num
  have mult : (1 - A * a.R) * A = A * (1 - a.R * A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
  have eq : ∀ k, update A a i e k =
      A e i * (1 - A * a.R : Matrix (Fin N) (Fin N) ℤ) e k := by
    intro k
    rw [update, Matrix.sub_apply, Matrix.one_apply]
  simp_rw [eq, mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, mult, Matrix.mul_apply,
    sum_eq_single_of_mem i (mem_univ i)]
  · have zero : (a.R * A) i j = 0 := by simp [Matrix.mul_apply, h.free i ok.1]
    rw [Matrix.sub_apply, zero, sub_zero, ← mul_assoc, sign, one_mul]
  intro t _ ne
  by_cases z : A e t = 0
  · rw [z, zero_mul]
  rw [Matrix.sub_apply, h.left t (ok.2.2 t ne z), sub_self, mul_zero]

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Propagation
