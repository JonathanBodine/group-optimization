import TrimodularIP.Toolkit.CircuitCode

/-! # A conforming TU circuit step with maximal integral coefficient -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}

open Circuits Representatives Sites
variable {p : Fin n} {w r q : Vec ℤ n}

def extract (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) :=
  if hn : z ≠ 0 then atPosition ht hz (pick_spec (Circuits.exists_coord hn)) else 0

theorem extract_spec (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) (hn : z ≠ 0) :
    Circuits.Circuit (null A) (extract ht hz) ∧ Conforms (realVec (extract ht hz)) (realVec z) := by
  rw [extract,dite_eq_left hn]
  have h := atPosition_spec ht hz (pick_spec (Circuits.exists_coord hn))
  exact ⟨h.1,h.2.1⟩

theorem extract_null (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) :
    A *ᵥ extract ht hz = 0 := by
  by_cases hn : z ≠ 0
  · exact null_iff.mp (extract_spec ht hz hn).1.elementary.mem
  simp [extract,hn]

def First (z q : Vec ℤ n) (i : Fin n) := q i ≠ 0 ∧ ∀ j, q j ≠ 0 → |z i| ≤ |z j|

theorem first_exists (z : Vec ℤ n) (hn : q ≠ 0) : ∃ i, First z q i := by
  obtain ⟨j,hj⟩ := Circuits.exists_coord hn
  obtain ⟨i,hi,h⟩ := exists_min_image (univ.filter fun i ↦ q i ≠ 0)
    (fun i ↦ |z i|) ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun j hj ↦ h j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

def amount (z q : Vec ℤ n) : ℤ :=
  if hn : q ≠ 0 then |z (pick (first_exists z hn))| else 0

theorem amount_spec (hn : q ≠ 0) :
    ∃ i, q i ≠ 0 ∧ amount z q = |z i| ∧ ∀ j, q j ≠ 0 → amount z q ≤ |z j| := by
  rw [amount,dite_eq_left hn]
  obtain ⟨ha,hb⟩ := pick_spec (first_exists z hn)
  exact ⟨_,ha,rfl,hb⟩

def after (z q : Vec ℤ n) : Vec ℤ n := z - amount z q • q

theorem peel_entries (ht : A.IsTotallyUnimodular) (hq : Circuits.Circuit (null A) q)
    (hc : Conforms (realVec q) (realVec z)) :
    0 < amount z q ∧ Conforms (realVec (after z q)) (realVec z) ∧
    (∀ j, |after z q j| ≤ |z j|) ∧ ∃ i, z i ≠ 0 ∧ after z q i = 0 := by
  have hn : q ≠ 0 := fun h ↦ hq.elementary.ne (by simp [h])
  obtain ⟨i,hi,he,hle⟩ := amount_spec (z := z) hn
  rw [abs_eq_max_neg] at he
  have hv := UnitSpace.of_null ht
  have hp : 0 < amount z q := by
    rw [he];have := sign_agrees hc i;omega
  have hh (j : Fin n) : (0 ≤ z j ∧ 0 ≤ after z q j ∧ after z q j ≤ z j) ∨
      (z j ≤ 0 ∧ after z q j ≤ 0 ∧ z j ≤ after z q j) := by
    have := abs_le.mp (hv.unit _ hq j)
    have := sign_agrees hc j
    specialize hle j
    rw [abs_eq_max_neg] at hle
    simp only [after,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases (show q j = 0 ∨ q j = 1 ∨ q j = -1 by omega) with h|h|h <;>
      simp only [h,mul_one,mul_neg_one,mul_zero] <;> omega
  refine ⟨hp,fun j ↦ ?_,fun j ↦ by have := hh j; simp only [abs_eq_max_neg];omega,i,?_,?_⟩
  · simp only [realVec_apply,Int.cast_eq_zero]
    refine ⟨by have := hh j;omega,?_⟩
    have hn' : 0 ≤ after z q j * z j :=
      (hh j).elim (fun h ↦ mul_nonneg h.2.1 h.1)
        (fun h ↦ mul_nonneg_of_nonpos_of_nonpos h.2.1 h.1)
    exact_mod_cast hn'
  · omega
  · have := abs_le.mp (hv.unit _ hq i)
    have := sign_agrees hc i
    rcases (show q i = 1 ∨ q i = -1 by omega) with h|h <;>
      simp [after,h,he] <;> omega

end GroupOptimization.TrimodularIP.Toolkit
