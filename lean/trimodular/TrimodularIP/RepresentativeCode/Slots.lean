import TrimodularIP.RepresentativeCode.Extract

/-! # Three signed-copy slots per coordinate -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Function
namespace Slots

def active (D : Finset (Fin n)) (r : Fin n → ℤ) :=
  univ.filter (fun t : Fin (n*3) ↦
    let i := (finProdFinEquiv.symm t).1
    let j := (finProdFinEquiv.symm t).2
    i ∈ D ∧ (j.val : ℤ) < |r i|)

def sign (r : Fin n → ℤ) (i : Fin n) : ℤ := if 0 < r i then 1 else -1

def rows (D : Finset (Fin n)) (r : Fin n → ℤ) (t : Fin (n*3)) : Fin n → ℤ :=
  if t ∈ active D r then
    let i := (finProdFinEquiv.symm t).1
    Pi.single i (sign r i)
  else 0

variable {D : Finset (Fin n)} {r : Fin n → ℤ} {x : Fin n → ℝ}

theorem rows_copy : Copies (rows D r) := by
  intro t
  unfold rows
  split
  · exact .inr ⟨(finProdFinEquiv.symm t).1,sign r ((finProdFinEquiv.symm t).1),by unfold sign;split <;> decide,by ext i; simp [Pi.single_apply]⟩
  exact .inl rfl

theorem rows_pad : Padded (rows D r) (active D r) := fun j hj ↦ by simp [rows,hj]

theorem rows_pos (hpos : ∀ i ∈ D, r i ≠ 0 → 0 < (r i : ℝ) * x i)
    (j : Fin (n*3)) (hj : j ∈ active D r) : 0 < realVec (rows D r j) ⬝ᵥ x := by
  let i := (finProdFinEquiv.symm j).1
  have hi : i ∈ D ∧ ((finProdFinEquiv.symm j).2.val : ℤ) < |r i| := (mem_filter.mp hj).2
  have hn : r i ≠ 0 := by intro h;have hl := hi.2;rw [h,abs_zero] at hl;omega
  have hh := hpos i hi.1 hn
  have hf : realVec (rows D r j) = Pi.single i (sign r i : ℝ) := by
    rw [show rows D r j = Pi.single i (sign r i) from ite_eq_left hj]
    ext k
    by_cases hk : k = i <;> simp [hk]
  rw [hf,single_dotProduct]
  rcases lt_or_gt_of_ne hn with h|h
  · have hh' : x i < 0 := neg_of_mul_pos_right hh (by exact_mod_cast h.le)
    simp [sign,not_lt.mpr h.le,hh']
  · have hh' : 0 < x i := pos_of_mul_pos_right hh (by exact_mod_cast h.le)
    simp [sign,h,hh']

theorem rows_value (hb : ∀ i, |r i| ≤ 3) (v : Fin n → ℤ) :
    (∑ t, rows D r t ⬝ᵥ v) + r ⬝ᵥ hide D v = r ⬝ᵥ v := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := 3)),Fintype.sum_prod_type,
    show r ⬝ᵥ hide D v = ∑ i, r i * hide D v i from rfl,show r ⬝ᵥ v = ∑ i, r i * v i from rfl,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [rows,active,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
  by_cases hi : i ∈ D
  · obtain ⟨hl,hu⟩ := abs_le.mp (hb i)
    interval_cases e : r i <;> norm_num [Fin.sum_univ_three,hi,sign,e] <;> ring
  simp [hi]

end Slots
end GroupOptimization.TrimodularIP.RepresentativeCode
