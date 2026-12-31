import GeneralDeltaChallenges.SortedAverage
import GeneralDeltaIP.SortedLift.Layers

/-! # Reflected layers, signs, and rounding intervals -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset

variable {N t : ℕ} {a b l u : ℤ}

theorem slice_spec (a : ℤ) (j : Fin N) :
    slice N a j * N ≤ a + j.val ∧ a + j.val < (slice N a j + 1) * N := by
  have pos : (0:ℤ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact ⟨(Int.le_ediv_iff_mul_le pos).mp le_rfl,lt_of_not_ge fun h ↦
    (show ¬ slice N a j + 1 ≤ slice N a j by omega) ((Int.le_ediv_iff_mul_le pos).mpr h)⟩

private theorem pos_of_index (j : Fin N) : (0:ℤ) < N := by
  exact_mod_cast Nat.zero_lt_of_lt j.isLt

private theorem reverse_val (j : Fin N) : (j.val:ℤ) + j.rev.val = N - (1:ℤ) := by
  have := j.isLt
  simp only [Fin.val_rev]
  omega

/-- Negating the total exchanges the two members of the pair. -/
theorem slice_neg (a : ℤ) (j : Fin N) : slice N (-a) j = -slice N a j.rev := by
  obtain ⟨l,u⟩ := slice_spec a j.rev
  have e := reverse_val j
  have pos := pos_of_index j
  apply le_antisymm
  · have h : ¬ -slice N a j.rev + 1 ≤ slice N (-a) j := by
      intro k
      have le := (Int.le_ediv_iff_mul_le pos).mp k
      linarith
    omega
  apply (Int.le_ediv_iff_mul_le pos).mpr
  linarith

theorem slice_zero (j : Fin N) : slice N 0 j = 0 := by
  have le : (j.val : ℤ) < N := by exact_mod_cast j.isLt
  simpa [slice] using Int.ediv_eq_zero_of_lt (Int.natCast_nonneg j.val) le

theorem place_center (A : Placement t) (h : Fin t → ℤ) (j : Fin N) :
    place A (center N h j) = center N (place A h) j := by
  funext i
  rcases hx : A i with _ | ⟨v,s⟩
  · simp [place,center,hx,slice_zero]
  cases s <;> simp [place,center,hx,Stable.Box.act,slice_neg]

theorem sum_rev {G : Type} [AddCommMonoid G] (f : Fin N → G) :
    (∑ j : Fin N, f j.rev) = ∑ j, f j := by
  let e : Equiv.Perm (Fin N) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  exact Equiv.sum_comp e f

theorem sum_slice (a : ℤ) (pos : 0 < N) : ∑ j, slice N a j = a := by
  have h := congrFun (layer_sum (fun _ ↦ a) pos) 0
  rw [Finset.sum_apply] at h
  exact h

theorem sum_center (h : Fin t → ℤ) (pos : 0 < N) :
    (∑ j, center N h j) = (2:ℤ) • h := by
  ext i
  simp only [Finset.sum_apply,center,sum_add_distrib,sum_rev,sum_slice _ pos,Pi.smul_apply,
    smul_eq_mul,two_mul]

/-- The pair differs from twice the mean by strictly less than one. -/
theorem center_bounds (h : Fin t → ℤ) (j : Fin N) (i : Fin t)
    (lo : N*l ≤ 2*h i) (hi : 2*h i ≤ N*u) :
    l ≤ center N h j i ∧ center N h j i ≤ u := by
  obtain ⟨a,b⟩ := slice_spec (h i) j
  obtain ⟨c,d⟩ := slice_spec (h i) j.rev
  have e := reverse_val j
  have p := (pos_of_index j).le
  unfold center
  constructor
  · by_contra! bad
    have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) p
    linarith
  by_contra! bad
  have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) p
  linarith

theorem slice_diff (j : Fin N) (lo : N*l ≤ a-b) (hi : a-b ≤ N*u) :
    l ≤ slice N a j - slice N b j ∧ slice N a j - slice N b j ≤ u := by
  obtain ⟨al,au⟩ := slice_spec a j
  obtain ⟨bl,bu⟩ := slice_spec b j
  have p := (pos_of_index j).le
  constructor
  · by_contra! bad
    have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) p
    linarith
  by_contra! bad
  have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) p
  linarith

theorem center_diff (h : Fin t → ℤ) (j : Fin N) (i k : Fin t)
    (lo : N*l ≤ h i - h k) (hi : h i - h k ≤ N*u) :
    2*l ≤ center N h j i - center N h j k ∧ center N h j i - center N h j k ≤ 2*u := by
  have := slice_diff j lo hi
  have := slice_diff j.rev lo hi
  unfold center
  omega

theorem center_fixed (h : Fin t → ℤ) (j : Fin N) (i k : Fin t)
    (eq : h i - h k = N*a) : center N h j i - center N h j k = 2*a := by
  obtain ⟨lo,hi⟩ := center_diff h j i k eq.ge eq.le
  exact hi.antisymm lo

theorem averageBounds : AverageBounds := by
  intro t N h pos
  refine ⟨sum_center h pos,fun j i _ _ ↦ center_bounds h j i,fun A j ↦ ⟨place_center A h j,?_⟩⟩
  rw [place_center]
  exact fun i k _ _ ↦ center_diff (place A h) j i k

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
