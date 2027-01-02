import TrimodularIP.Toolkit.BoxSolve
import TrimodularIP.Toolkit.Rational

/-!
# LP alternatives for the reduction in the introduction

Paper II supplies rational certificates for arbitrary integer matrices.
Clearing the denominators of a direction preserves strict improvement.
Neither the attainment nor the direction claim requires a minor bound.
-/

namespace GroupOptimization.TrimodularIP.Introduction

open Matrix Circuits IP Polyhedra GroupConstrainedIP Certificates

variable {m n : ℕ} {A : Mat ℤ m n} {b : Vec ℤ m} {c : Vec ℚ n}

theorem max_or_ray (hx : ∃ x : Vec ℝ n, realMat A *ᵥ x ≤ realVec b) (c : Vec ℚ n) :
    (∃ x : Vec ℝ n, realMat A *ᵥ x ≤ realVec b ∧
      ∀ y, realMat A *ᵥ y ≤ realVec b → LP.toReal c ⬝ᵥ y ≤ LP.toReal c ⬝ᵥ x) ∨
    ∃ d : Vec ℤ n, A *ᵥ d ≤ 0 ∧ 0 < LP.toReal c ⬝ᵥ realVec d := by
  let C : Fractions n := ⟨fun i ↦ (c i).num, fun i ↦ (c i).den, fun i ↦ (c i).den_pos⟩
  have he : C.val = c := funext fun i ↦ Rat.num_div_den (c i)
  have hr := correct Toolkit.certified.1 A (Toolkit.integralCost b) C
  rw [Toolkit.integral_value,he] at hr
  rcases hr with ⟨v,_,hn,hd,hb⟩ | ⟨_,d,_,_,hd,hc⟩ | ⟨x,y,_,hf,hy,hd,hv,_⟩
  · obtain ⟨x,hx⟩ := hx
    exfalso
    apply LP.farkas (A := A) hn hd hb (z := x)
    rwa [LP.cast_int]
  · have hp : 0 < (factor d : ℝ) := by exact_mod_cast positive d
    have hs : realVec (clearVec d) = (factor d : ℝ) • LP.toReal d.val :=
      Toolkit.clear_real d
    refine .inr ⟨clearVec d,?_,?_⟩
    · have hn : realVec (A *ᵥ clearVec d) ≤ 0 := by
        rw [realVec_mulVec,hs,mulVec_smul]
        exact fun i ↦ mul_nonpos_of_nonneg_of_nonpos hp.le (LP.real_direction (A := A) hd i)
      intro i
      exact_mod_cast (show ((A *ᵥ clearVec d) i : ℝ) ≤ 0 from hn i)
    rw [hs,dotProduct_smul,smul_eq_mul,LP.cast_dot]
    exact mul_pos hp (Rat.cast_pos.mpr hc)
  refine .inl ⟨LP.toReal x.val,?_,fun z hz ↦ ?_⟩
  · have ht := LP.real_feasible (A := A) hf
    rw [LP.cast_int] at ht
    exact ht
  apply LP.optimal (A := A) (x := x.val) hy hd rfl hv.symm (z := z)
  rwa [LP.cast_int]

theorem improving_ray
    (hu : ∀ B : ℝ, ∃ x : Vec ℝ n, realMat A *ᵥ x ≤ realVec b ∧ B < LP.toReal c ⬝ᵥ x) :
    ∃ d : Vec ℤ n, A *ᵥ d ≤ 0 ∧ 0 < LP.toReal c ⬝ᵥ realVec d := by
  obtain ⟨x,hx,_⟩ := hu 0
  rcases max_or_ray (A := A) (b := b) ⟨x,hx⟩ c with ⟨z,_,hz⟩ | hd
  · obtain ⟨y,hy,hgt⟩ := hu (LP.toReal c ⬝ᵥ z)
    exact (hgt.not_ge (hz y hy)).elim
  exact hd

theorem bounded_max (hx : ∃ x : Vec ℝ n, realMat A *ᵥ x ≤ realVec b)
    (hb : ∃ B : ℝ, ∀ x : Vec ℝ n, realMat A *ᵥ x ≤ realVec b → LP.toReal c ⬝ᵥ x ≤ B) :
    ∃ x : Vec ℝ n, realMat A *ᵥ x ≤ realVec b ∧
      ∀ y, realMat A *ᵥ y ≤ realVec b → LP.toReal c ⬝ᵥ y ≤ LP.toReal c ⬝ᵥ x := by
  rcases max_or_ray hx c with h | ⟨d,hd,hp⟩
  · exact h
  obtain ⟨x,hx⟩ := hx
  obtain ⟨B,hb⟩ := hb
  let t := (B - LP.toReal c ⬝ᵥ x + 1) / (LP.toReal c ⬝ᵥ realVec d)
  have ht : 0 ≤ t := div_nonneg (by linarith [hb x hx]) hp.le
  have hf : realMat A *ᵥ (x + t • realVec d) ≤ realVec b := by
    rw [mulVec_add,mulVec_smul,← realVec_mulVec]
    refine le_trans (add_le_of_nonpos_right ?_) hx
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos ht
      (show ((A *ᵥ d) i : ℝ) ≤ 0 by exact_mod_cast (show (A *ᵥ d) i ≤ 0 from hd i))
  have h := hb _ hf
  unfold t at h
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne'] at h
  linarith

end GroupOptimization.TrimodularIP.Introduction
