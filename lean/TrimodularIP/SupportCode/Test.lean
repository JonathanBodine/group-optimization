import TrimodularIP.SupportCode.Dual

/-! # Exact membership test for a cost ceiling on the current mask -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {r : Vec ℤ m} {x : Vec ℚ m} {y : Vec ℝ n}
  {S U : Finset (Fin m)} {b : ℚ}

def Accept (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) (b : ℚ) (S : Finset (Fin m)) :=
  (run A r x S).tag = 1 ∧ (run A r x S).value ≤ b

theorem Admits.mono (h : Admits A r x b S) (hs : S ⊆ U) : Admits A r x b U := by
  obtain ⟨a,ha,he,hb⟩ := h
  exact ⟨a,ha.trans hs,he,hb⟩

theorem Admits.bounded (h : Admits A r x b S) {z : Vec ℚ n}
    (hz : overQ (system S A) *ᵥ z ≤ bounds x) :
    target A r ⬝ᵥ z ≤ b := by
  obtain ⟨a,ha,he,hb⟩ := h
  obtain ⟨hl,hu⟩ := (box_iff S A (LP.toReal z) x).mp (LP.real_feasible hz)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [← LP.cast_dot,target_eq,← he,← keep_dot ha]
  exact (le_cost a hl hu).trans hb

theorem Admits.ray (h : Admits A r x b S) {z : Vec ℚ n}
    (hz : overQ (system S A) *ᵥ z ≤ 0) : target A r ⬝ᵥ z ≤ 0 := by
  have he : bounds (0 : Vec ℚ m) = 0 := by
    ext i
    cases i using Fin.addCases <;> simp only [bounds,Fin.append_left,Fin.append_right,Pi.zero_apply]
  refine Admits.bounded (x := 0) (S := S) ?_ (he.symm ▸ hz)
  obtain ⟨a,ha,hu,_⟩ := h
  exact ⟨a,ha,hu,by simp [cost]⟩

theorem accepts_iff (hx : 0 ≤ x) : Accept A r x b S ↔ Admits A r x b S := by
  rcases run_valid A r x S with ⟨_,hn,_,hlt⟩|⟨ht,ho,hy,he,hc,hb⟩|⟨ht,_,hd,hlt⟩
  · exact (hlt.not_ge (sum_nonneg fun i _ ↦ mul_nonneg (bounds_nonneg hx i) (hn i))).elim
  · constructor
    · rintro ⟨_,hl⟩
      obtain ⟨a,ha,he',hw⟩ := dual_row hx hy he
      rw [hb] at hw
      exact ⟨a,ha,he',hw.trans (Rat.cast_le.mpr hl)⟩
    intro h
    exact ⟨ht,hc ▸ h.bounded ho⟩
  exact ⟨fun h ↦ (by have := h.1; omega),fun h ↦ (hlt.not_ge (h.ray hd)).elim⟩

def optimum (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) := (run A r x univ).value

theorem initial (hx : 0 ≤ x) (A : Mat ℤ m n) (r : Vec ℤ m) :
    Admits A r x (optimum A r x) univ ∧
    ∀ a, Agrees A r a → (optimum A r x : ℝ) ≤ cost a (LP.toReal x) := by
  rcases run_valid A r x univ with ⟨_,hn,_,hlt⟩|⟨ht,ho,hy,he,hc,hb⟩|⟨_,_,hd,hlt⟩
  · exact (hlt.not_ge (sum_nonneg fun i _ ↦ mul_nonneg (bounds_nonneg hx i) (hn i))).elim
  · refine ⟨(accepts_iff hx).mp ⟨ht,le_rfl⟩,fun a ha ↦ ?_⟩
    obtain ⟨hl,hu⟩ := (box_iff univ A _ x).mp (LP.real_feasible ho)
    rw [optimum,← hc,← LP.cast_dot,target_eq,← ha,← keep_dot (S := univ)
      (a := a) (by simp)]
    exact le_cost a hl hu
  have h : Admits A r (0 : Vec ℚ m) 0 univ :=
    ⟨realVec r,by simp,fun _ ↦ rfl,by simp [cost]⟩
  exact (hlt.not_ge (h.ray hd)).elim

end GroupOptimization.TrimodularIP.UnitBox.SupportCode
