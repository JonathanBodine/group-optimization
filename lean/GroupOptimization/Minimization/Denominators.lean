import GroupOptimization.Minimization.LinearBounds

/-!
# Tracking a common denominator of the active mixture

All denominators here are witnesses in the bit-size proof. The algorithm computes
only the original rational expressions. A product over an empty family is one.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open GroupOptimization.RationalTape
open scoped Matrix

/-- D clears x. D itself need never be represented by the machine. -/
def Clears (D : ℕ) (x : ℚ) : Prop := x.den ∣ D

variable {D E n B : ℕ} {x y : ℚ} {ι : Type*}

namespace Clears

theorem mono (h : Clears D x) (hd : D ∣ E) : Clears E x := dvd_trans h hd

theorem zero (D : ℕ) : Clears D 0 := by simp [Clears]

theorem one (D : ℕ) : Clears D 1 := by simp [Clears]

theorem add (hx : Clears D x) (hy : Clears D y) : Clears D (x+y) :=
  (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd hx hy)

theorem sub (hx : Clears D x) (hy : Clears D y) : Clears D (x-y) :=
  (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd hx hy)

theorem neg (hx : Clears D x) : Clears D (-x) := by simpa [Clears] using hx

theorem mul (hx : Clears D x) (hy : Clears E y) : Clears (D*E) (x*y) :=
  (Rat.mul_den_dvd ..).trans (mul_dvd_mul hx hy)

theorem sum {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, Clears D (f i)) :
    Clears D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem unit_size (h : Clears D x) (hd : 0 < D) (hx : 0 ≤ x) (hy : x ≤ 1) :
    ratSize x ≤ 2 * D.size + 1 := by
  have hlo := Rat.num_nonneg.mpr hx
  have hhi : x.num ≤ (x.den : ℤ) := by simpa using (Rat.le_iff x 1).mp hy
  have hd' := Nat.le_of_dvd hd h
  have hq := Nat.size_le_size hd'
  have hnum := Nat.size_le_size (show x.num.natAbs ≤ D by omega)
  unfold ratSize
  omega

end Clears

/-- One product clears an entire batch of fresh coefficients. -/
def denominators [Fintype ι] (f : ι → ℚ) : ℕ := ∏ i, (f i).den

theorem denominator_pos [Fintype ι] (f : ι → ℚ) : 0 < denominators f :=
  Finset.prod_pos fun i _ ↦ (f i).pos

theorem denominator_clears [Fintype ι] (f : ι → ℚ) (i : ι) :
    Clears (denominators f) (f i) :=
  Finset.dvd_prod_of_mem (fun j ↦ (f j).den) (Finset.mem_univ i)

private theorem prod_size (s : Finset ι) (f : ι → ℕ) (hf : ∀ i, (f i).size ≤ B) :
    (∏ i ∈ s, f i).size ≤ s.card * B + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    exact (Nat.size_mul_le ..).trans (by have := hf a; omega)

theorem denominator_size [Fintype ι] {f : ι → ℚ}
    (hn : Fintype.card ι ≤ n) (hf : ∀ i, ratSize (f i) ≤ B) :
    (denominators f).size ≤ n * B + 1 := by
  refine (prod_size _ _ (B := B) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
  intro i
  have := hf i
  unfold ratSize at this
  omega

/-- Multiplication by a rectangular matrix increases the common width only additively.
The original width is counted just once even though each entry is used many times. -/
theorem clear_mulVec {κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℚ} {x : κ → ℚ} (hx : ∀ j, Clears D (x j)) (i : ι) :
    Clears (D * denominators (fun p : ι × κ ↦ A p.1 p.2)) ((A *ᵥ x) i) := by
  refine Clears.sum fun j _ ↦ ?_
  dsimp only
  rw [mul_comm (A i j)]
  exact (hx j).mul (denominator_clears (fun p : ι × κ ↦ A p.1 p.2) (i, j))

end GroupOptimization.GroupSFM.Schrijver
