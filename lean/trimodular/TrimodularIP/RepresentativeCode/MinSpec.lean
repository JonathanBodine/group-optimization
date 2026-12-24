import TrimodularIP.RepresentativeCode.RowCode

/-! # Bounded sign-constrained rows and final box-dual extraction -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Toolkit GroupConstrainedIP.Certificates

namespace Minimum

variable {C : Mat ℤ n m} {x h w : Fin n → ℤ} {M : ℤ}
    {P N : Finset (Fin n)} {y : Fin (n+n) → ℤ}


open Sites
variable {a : Fin n → ℝ}

def plus (a : Fin n → ℝ) := univ.filter fun i ↦ 0 < a i

def negative (a : Fin n → ℝ) := univ.filter fun i ↦ a i < 0

theorem permits_iff : permits (plus a) (negative a) w ↔ Conforms (realVec w) a := by
  simp only [permits,plus,negative,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hp,hn⟩ i
    rcases lt_trichotomy (w i) 0 with h|h|h
    · have ht := hn i h
      exact ⟨fun h0 ↦ (ht.ne h0).elim,
        (mul_pos_of_neg_of_neg (by simpa using h) ht).le⟩
    · simp [h]
    have ht := hp i h
    exact ⟨fun h0 ↦ (ht.ne' h0).elim,(mul_pos (by simpa using h) ht).le⟩
  intro h
  constructor
  · intro i hi
    exact pos_of_mul_pos_left (h.strict (i := i) (by simp [hi.ne'])) (by simpa using hi.le)
  intro i hi
  exact neg_of_mul_pos_left (h.strict (i := i) (by simp [hi.ne])) (by simpa using hi.le)

theorem signed_exists (hv : UnitSpace (columns C))
    (ha : ∀ v ∈ columns C, a ⬝ᵥ v = realVec h ⬝ᵥ v)
    (hb : ∀ q, Circuits.Circuit (columns C) q → |h ⬝ᵥ q| ≤ 3) (hx : 0 ≤ x) :
    ∃ w, Fits C h (plus a) (negative a) 3 w ∧
      cost (realVec w) (realVec x) ≤ cost a (realVec x) := by
  have hi : IntegralOn (columns C) a :=
    fun q hq ↦ ⟨_,(ha _ hq).trans (realVec_dot _ _)⟩
  obtain ⟨w,hc,he,hs,hm⟩ := integralSignedMinimum hv hi
    (show 0 ≤ realVec x from fun i ↦ by simpa using hx i)
  have eq := fun v hv ↦ (he v hv).trans (ha v hv)
  exact ⟨w,⟨rep_iff.mpr eq,permits_iff.mpr hc,independent_bound (by decide) hv hs eq hb⟩,
    hm a (Conforms.refl _) (fun _ _ ↦ rfl)⟩

def magnitude (h : Fin n → ℤ) : ℤ := ∑ i, |h i|

theorem magnitude_nonneg (h : Fin n → ℤ) : 0 ≤ magnitude h :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem absolute (hv : UnitSpace (columns C)) (h : Fin n → ℤ) (hx : 0 ≤ x) :
    ∃ w, Fits C h univ univ (magnitude h) w ∧
      ∃ z ∈ columns C, -realVec x ≤ z ∧ z ≤ realVec x ∧
        cost (realVec w) (realVec x) = realVec h ⬝ᵥ z := by
  obtain ⟨z,w,hz,hl,hu,he,hs,hc,_⟩ := integralBoxDuality hv (integral_row _ h)
    (show 0 ≤ realVec x from fun i ↦ by simpa using hx i)
  refine ⟨w,⟨rep_iff.mpr he,⟨fun _ _ ↦ mem_univ _,fun _ _ ↦ mem_univ _⟩,
    independent_bound (magnitude_nonneg h) hv hs he ?_⟩,z,hz,hl,hu,hc⟩
  intro q hq
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv.unit _ hq i)

end Minimum

end GroupOptimization.TrimodularIP.RepresentativeCode
