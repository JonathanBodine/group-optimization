import TrimodularIP.Reduction.Strip
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRows

/-!
# Translating the proximity window, Proposition 2.3 Step 2
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

def shift (v : Fin n → ℚ) : Fin n → ℤ := fun i ↦ ⌊v i⌋

def offset (M : Mat ℤ m n) (v : Fin n → ℚ) (i : Fin m) : ℚ :=
  (overQ M *ᵥ v) i - (M *ᵥ shift v) i

def lower (M : Mat ℤ m n) (v : Fin n → ℚ) (i : Fin m) : ℤ :=
  ⌈offset M v i - 3*n⌉

def upper (M : Mat ℤ m n) (b : Vec ℤ m) (v : Fin n → ℚ) (i : Fin m) : ℤ :=
  min ⌊offset M v i + 3*n⌋ (b i - (M *ᵥ shift v) i)

def window (M : Mat ℤ m n) (b : Vec ℤ m) (v : Fin n → ℚ) : Strip (Fin m) n :=
  ⟨M,lower M v,fun i ↦ (upper M b v i - lower M v i).toNat⟩

variable {M : Mat ℤ m n} {b : Vec ℤ m} {v : Fin n → ℚ}

theorem offset_bound (hm : ∀ i j, |M i j| ≤ 3) (v : Fin n → ℚ) (i : Fin m) :
    |offset M v i| ≤ 3*(n:ℚ) := by
  have he : offset M v i = (overQ M *ᵥ (v - intVec ℚ (shift v))) i := by
    rw [mulVec_sub,CircuitRows.product]
    rfl
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (j : Fin n) : |overQ M i j * (v - intVec ℚ (shift v)) j| ≤ 3 := by
    have ha : |overQ M i j| ≤ 3 := by
      change |(M i j:ℚ)| ≤ 3
      exact_mod_cast hm i j
    have ht : |(v - intVec ℚ (shift v)) j| ≤ 1 := by
      change |v j - (⌊v j⌋:ℚ)| ≤ 1
      exact abs_le.mpr ⟨by linarith [Int.floor_le (v j)],by linarith [Int.lt_floor_add_one (v j)]⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by simpa using ha)
  simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ ↦ hb j)

theorem ordered (hn : 1 ≤ n) (hv : overQ M *ᵥ v ≤ intVec ℚ b) (i : Fin m) :
    lower M v i ≤ upper M b v i := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  unfold lower upper
  apply le_min
  · exact Int.ceil_le.mpr (by
      linarith [Int.lt_floor_add_one (offset M v i + 3*(n:ℚ))])
  · apply Int.ceil_le.mpr
    unfold offset
    rw [Int.cast_sub]
    linarith [show (overQ M *ᵥ v) i ≤ (b i:ℚ) from hv i]

theorem endpoints (hn : 1 ≤ n) (hv : overQ M *ᵥ v ≤ intVec ℚ b)
    (hm : ∀ i j, |M i j| ≤ 3) (i : Fin m) :
    |lower M v i| ≤ 6*(n:ℤ) ∧ |upper M b v i| ≤ 6*(n:ℤ) ∧
      upper M b v i - lower M v i ≤ 6*(n:ℤ) := by
  have hl : offset M v i - 3*(n:ℚ) ≤ lower M v i := Int.le_ceil _
  have hu : (upper M b v i:ℚ) ≤ offset M v i + 3*(n:ℚ) :=
    Int.le_floor.mp (min_le_left _ _)
  have ho : (lower M v i:ℚ) ≤ upper M b v i := by exact_mod_cast ordered hn hv i
  have he := abs_le.mp (offset_bound hm v i)
  have ha : |(lower M v i:ℚ)| ≤ 6*(n:ℚ) ∧ |(upper M b v i:ℚ)| ≤ 6*(n:ℚ) ∧
      (upper M b v i:ℚ) - lower M v i ≤ 6*(n:ℚ) := by
    simp only [abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith
  exact_mod_cast ha

theorem allows_row (hn : 1 ≤ n) (hv : overQ M *ᵥ v ≤ intVec ℚ b)
    (y : Fin n → ℤ) (i : Fin m) :
    (lower M v i ≤ (M *ᵥ y) i ∧ (M *ᵥ y) i ≤ lower M v i + (window M b v).k i) ↔
      (M *ᵥ (shift v+y)) i ≤ b i ∧
        |(overQ M *ᵥ (intVec ℚ (shift v+y) - v)) i| ≤ 3*(n:ℚ) := by
  have he : lower M v i + ((window M b v).k i:ℤ) = upper M b v i := by
    change lower M v i + ((upper M b v i - lower M v i).toNat:ℤ) = _
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (ordered hn hv i))]
    ring
  rw [he,lower,upper,Int.ceil_le,le_min_iff,Int.le_floor,mulVec_sub,CircuitRows.product,
    mulVec_add,Pi.sub_apply,Pi.add_apply,abs_le]
  simp only [intVec,offset,Pi.add_apply,Int.cast_add]
  constructor
  · rintro ⟨hl,hu,hb⟩
    exact ⟨by omega,by constructor <;> linarith⟩
  · rintro ⟨hb,hl,hu⟩
    exact ⟨by linarith,by linarith,by omega⟩

def Near (M : Mat ℤ m n) (v : Fin n → ℚ) (x : Fin n → ℤ) : Prop :=
  ∀ i, |(overQ M *ᵥ (intVec ℚ x - v)) i| ≤ 3*(n:ℚ)

theorem allows_window (hn : 1 ≤ n) (hv : overQ M *ᵥ v ≤ intVec ℚ b)
    (y : Fin n → ℤ) :
    (window M b v).Allows y ↔ M *ᵥ (shift v+y) ≤ b ∧ Near M v (shift v+y) := by
  constructor
  · intro h
    exact ⟨fun i ↦ ((allows_row hn hv y i).mp (h i)).1,
      fun i ↦ ((allows_row hn hv y i).mp (h i)).2⟩
  rintro ⟨h,h'⟩ i
  exact (allows_row hn hv y i).mpr ⟨h i,h' i⟩

theorem window_bounds (hn : 1 ≤ n) (hv : overQ M *ᵥ v ≤ intVec ℚ b)
    (hm : ∀ i j, |M i j| ≤ 3) (i : Fin m) :
    |(window M b v).l i| ≤ 6*(n:ℤ) ∧ (window M b v).k i ≤ 6*n := by
  obtain ⟨ha,_,hc⟩ := endpoints hn hv hm i
  exact ⟨ha,by simp only [window]; omega⟩

end GroupOptimization.TrimodularIP.Short
