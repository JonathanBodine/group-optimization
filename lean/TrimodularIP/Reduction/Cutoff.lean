import TrimodularIP.Reduction.Compress
import TrimodularIP.Reduction.Difference
import TrimodularIP.Reduction.Strip

/-!
# The short cost preserves the order of all allowed pairs
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

def cutoff (n : ℕ) := 12 * n^2

theorem choose_cost (w : Fin n → ℤ) :
    ∃ u : Fin n → ℤ, (∀ j, (u j).natAbs ≤ WeightCap n (cutoff n)) ∧
      Preserves w u (cutoff n) ∧ (w = 0 → u = 0) := by
  by_cases hw : w = 0
  · exact ⟨0,by simp,by simp [Preserves,hw],fun _ ↦ rfl⟩
  obtain ⟨u,hs,hp⟩ := compress_exists w (cutoff n)
  exact ⟨u,hs,hp,fun h ↦ (hw h).elim⟩

namespace Strip

variable {S : Strip ι n} {u w x y : Fin n → ℤ}

theorem short_difference (hn : 1 ≤ n) (hb : HasBlock S.M)
    (hk : ∀ i, S.k i ≤ 6*n) (hx : S.Allows x) (hy : S.Allows y) :
    (∑ j, |(x-y) j|) < (cutoff n:ℤ) := by
  simp only [cutoff,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply difference hn hb
  intro i
  have h := hx i
  have h' := hy i
  have := hk i
  rw [mulVec_sub,Pi.sub_apply,abs_le]
  omega

theorem ordered_cost (hn : 1 ≤ n) (hb : HasBlock S.M)
    (hk : ∀ i, S.k i ≤ 6*n) (hp : Preserves w u (cutoff n))
    (hx : S.Allows x) (hy : S.Allows y) :
    u ⬝ᵥ y ≤ u ⬝ᵥ x ↔ w ⬝ᵥ y ≤ w ⬝ᵥ x := by
  simpa only [dotProduct_sub,sub_nonneg] using hp _ (short_difference hn hb hk hx hy)

theorem uncompress (hn : 1 ≤ n) (hb : HasBlock S.M) (hk : ∀ i, S.k i ≤ 6*n)
    (hp : Preserves w u (cutoff n)) {o} (ho : S.Optimum u o) : S.Optimum w o := by
  cases o with
  | none => exact ho
  | some x =>
    exact ⟨ho.1,fun y hy ↦ (ordered_cost hn hb hk hp ho.1 hy).mp (ho.2 _ hy)⟩

end Strip

/-- A polynomial bound on the magnitude in bits. This bound on the result
does not assert an implementation cost. -/
theorem cap_bits (n : ℕ) :
    WeightCap n (cutoff n) ≤ 2 ^ (n + n*n + (12*n^2 + 1)*n) := by
  have hn := (Nat.lt_two_pow_self (n := n)).le
  have hc := (Nat.lt_two_pow_self (n := cutoff n + 1)).le
  have he : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
  calc
    _ ≤ 2^n * ((2^n)^n * (2^(cutoff n + 1))^n) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul he (Nat.pow_le_pow_left hc n))
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add,cutoff,add_assoc]

end GroupOptimization.TrimodularIP.Short
