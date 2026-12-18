import GroupOptimization.Minimization.Cube
import GroupOptimization.LinearAlgebra.ArithmeticAlgorithms

/-!
# Width estimates for rational linear systems

The only determinant bound used here is RationalSolve's result for a matrix selected from a finite
list of rational data. Applying it to a system and a single changed column bounds each
component of the solution independently of the number of elimination steps.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open Machine GroupOptimization.RationalTape Matrix

variable {ι : Type*} [Fintype ι] {n B : ℕ}

theorem size_sum (f : ι → ℚ) (hn : Fintype.card ι ≤ n) (hf : ∀ i, ratSize (f i) ≤ B) :
    ratSize (∑ i, f i) ≤ 2 * (n * B) + 3 := by
  refine (ratSize_sum _ _).trans ?_
  gcongr
  calc
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ ↦ hf i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B hn

variable [DecidableEq ι]

private theorem size_det (A : Matrix ι ι ℚ) (hn : Fintype.card ι ≤ n)
    (ha : ∀ i j, ratSize (A i j) ≤ B) :
    ratSize A.det ≤ 16 * (n * n * (B + 1) + 1)^2 := by
  let xs := (Finset.univ : Finset (ι × ι)).toList.map fun ij ↦ A ij.1 ij.2
  have hm (i j) : A i j ∈ xs := List.mem_map.mpr ⟨(i, j), by simp, rfl⟩
  have hl : xs.length = Fintype.card ι * Fintype.card ι := by simp [xs]
  have hk : Fintype.card ι ≤ entriesSize xs + 1 := by
    unfold entriesSize
    rw [hl]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card ι)
    rw [sq] at this
    omega
  have hs : (xs.map ratSize).sum ≤ xs.length * B := by
    have ht := (xs.map ratSize).sum_le_length_nsmul B (by
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact ha p.1 p.2)
    simpa using ht
  have he : entriesSize xs ≤ n * n * (B + 1) := by
    have hw := Nat.mul_le_mul_right (B+1) (Nat.mul_le_mul hn hn)
    rw [← hl, Nat.mul_add, Nat.mul_one] at hw
    unfold entriesSize
    omega
  exact (RationalSolve.selectedDet_ratSize xs A hm hk).trans (by gcongr)

/-- Permitted component size for any system of order at most n and register size at most B. -/
def linearSize (n B : ℕ) := 32 * (n * n * (B + 1) + 1)^2

theorem size_solution {A : Matrix ι ι ℚ} {x b : ι → ℚ}
    (hn : Fintype.card ι ≤ n) (hd : A.det ≠ 0) (he : A *ᵥ x = b)
    (ha : ∀ i j, ratSize (A i j) ≤ B) (hb : ∀ i, ratSize (b i) ≤ B) (i : ι) :
    ratSize (x i) ≤ linearSize n B := by
  have hz : ∀ j k, ratSize (A.updateCol i b j k) ≤ B := by
    intro j k
    by_cases h : k = i
    · subst k; simpa using hb j
    · rw [updateCol_ne h]; exact ha j k
  have hc : b = fun j ↦ ∑ k, x k • A j k := by
    rw [← he]
    ext j
    simp [mulVec, dotProduct, mul_comm]
  have eq : x i = (A.updateCol i b).det / A.det := by
    rw [hc, det_updateCol_sum]
    exact (mul_div_cancel_right₀ _ hd).symm
  rw [eq]
  exact (ratSize_div _ _ hd).trans ((Nat.add_le_add
    (size_det _ hn hz) (size_det _ hn ha)).trans (by unfold linearSize; omega))

/-- A maintained left inverse has polynomially bounded entries at *every* basis,
even after polynomially many column exchanges. -/
theorem size_inverse {A T : Matrix ι ι ℚ} (hn : Fintype.card ι ≤ n)
    (ht : T * A = 1) (ha : ∀ i j, ratSize (A i j) ≤ B) (i j : ι) :
    ratSize (T i j) ≤ linearSize n (B + 3) := by
  have hd := congrArg Matrix.det ht
  rw [det_mul, det_one] at hd
  have hr : A * T = 1 := mul_eq_one_comm.mp ht
  have he : A *ᵥ (fun k ↦ T k j) = fun k ↦ (1 : Matrix ι ι ℚ) k j :=
    funext fun k ↦ congrFun (congrFun hr k) j
  apply size_solution hn (right_ne_zero_of_mul_eq_one hd) he (fun a b ↦ (ha a b).trans
    (Nat.le_add_right ..))
  intro k
  rw [Matrix.one_apply]
  split <;> simp

theorem growth_linear {Ω : Type*} {E : Env Ω} {a b : Ω → ℕ → ℕ}
    (ha : Growth E a) (hb : Growth E b) :
    Growth E (fun u B ↦ linearSize (a u B) (b u B)) :=
  (Growth.const 32).mul ((((ha.mul ha).mul (hb.add (.const 1))).add (.const 1)).pow 2)

end GroupOptimization.GroupSFM.Schrijver
