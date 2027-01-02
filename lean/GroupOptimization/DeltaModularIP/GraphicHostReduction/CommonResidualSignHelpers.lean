import GroupOptimization.DeltaModularIP.GraphicHostReduction.PrivateBasesAndResidualsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable {m : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X 2)
    (dim : finrank ℚ (shared H X) = 2)

theorem commonResidualSign_aux_coord (i j : Fin 2) :
    D.common (D.w j) i = if i = j then 1 else 0 := by
  simp [Coordinates.common,privateBasesAndResiduals_aux_w,Pi.single_apply]

include dim in
theorem commonResidualSign_aux_expand {Z} {u} (hu : u ∈ D.residuals Z) :
    u = D.common u 0 • D.w 0 + D.common u 1 • D.w 1 := by
  obtain ⟨B,c,rfl⟩ := hu
  have h := privateBasesAndResiduals_aux_in dim B c
  apply privateBasesAndResiduals_aux_eq D
  · intro Z'
    rw [privateBasesAndResiduals_aux_zero D dim h,privateBasesAndResiduals_aux_zero D dim
      ((shared H X).add_mem ((shared H X).smul_mem _ (D.inShared 0))
        ((shared H X).smul_mem _ (D.inShared 1)))]
  · change _ = privateBasesAndResiduals_aux_common D (_ + _)
    rw [map_add,map_smul,map_smul]
    ext i
    change _ = D.common (B.ρ c) 0 * D.common (D.w 0) i + D.common (B.ρ c) 1 * D.common (D.w 1) i
    fin_cases i <;> simp [commonResidualSign_aux_coord]

theorem commonResidualSign_aux_outside {d : ℕ} {S : Set (Fin d → ℚ)}
    (three : ∃ u : Fin 3 → Fin d → ℚ, (∀ i, u i ∈ S ∧ u i ≠ 0) ∧
      Pairwise fun i j ↦ ¬ Parallel (u i) (u j)) (a b : Fin d → ℚ) :
    ∃ u ∈ S, u ≠ 0 ∧ u ∉ Submodule.span ℚ {a} ∧ u ∉ Submodule.span ℚ {b} := by
  obtain ⟨u,h,p⟩ := three
  have diff (v : Fin d → ℚ) (i j) (ij : i ≠ j)
      (hi : u i ∈ Submodule.span ℚ {v}) (hj : u j ∈ Submodule.span ℚ {v}) : False := by
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hi
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hj
    have tn : t ≠ 0 := by rintro rfl; exact (h j).2 (by rw [← ht,zero_smul])
    exact p ij ⟨(h i).2,(h j).2,s/t,by rw [← ht,smul_smul,div_mul_cancel₀ _ tn,hs]⟩
  by_contra! no
  have choice (i) : u i ∈ Submodule.span ℚ {a} ∨ u i ∈ Submodule.span ℚ {b} :=
    or_iff_not_imp_left.mpr (no (u i) (h i).1 (h i).2)
  rcases choice 0 with h0|h0
  · exact diff b 1 2 (by decide) ((choice 1).resolve_left (diff a 0 1 (by decide) h0))
      ((choice 2).resolve_left (diff a 0 2 (by decide) h0))
  exact diff a 1 2 (by decide) ((choice 1).resolve_right (diff b 0 1 (by decide) h0))
    ((choice 2).resolve_right (diff b 0 2 (by decide) h0))

def commonResidualSign_aux_pair (D : Coordinates H X 2) (η : ℤˣ) :=
  D.w 0 + ((η : ℤ) : ℚ) • D.w 1

theorem commonResidualSign_aux_diag (η : ℤˣ) :
    D.common (commonResidualSign_aux_pair D η) 0 = 1 ∧
    D.common (commonResidualSign_aux_pair D η) 1 = (η : ℤ) := by
  have eq : D.common (commonResidualSign_aux_pair D η) =
      D.common (D.w 0) + ((η : ℤ) : ℚ) • D.common (D.w 1) :=
    (map_add (privateBasesAndResiduals_aux_common D) _ _).trans
      (congrArg (_ + ·) (map_smul (privateBasesAndResiduals_aux_common D) _ _))
  simp [eq,commonResidualSign_aux_coord]

def commonResidualSign_aux_pm {d : ℕ} (u v : Fin d → ℚ) := u = v ∨ u = -v

def commonResidualSign_aux_det (D : Coordinates H X 2) (x y : Fin H.d → ℚ) :=
  D.common x 0 * D.common y 1 - D.common x 1 * D.common y 0

theorem commonResidualSign_aux_neg (x) :
    D.common (-x) = -D.common x := map_neg (privateBasesAndResiduals_aux_common D) x

theorem commonResidualSign_aux_detneg (x v) :
    commonResidualSign_aux_det D (-x) v = -commonResidualSign_aux_det D x v := by
  simp only [commonResidualSign_aux_det,commonResidualSign_aux_neg,Pi.neg_apply]
  ring

theorem commonResidualSign_aux_pick {x}
    (hx₀ : x ∉ Submodule.span ℚ {D.w 0}) (hx₁ : x ∉ Submodule.span ℚ {D.w 1})
    (expand : x = D.common x 0 • D.w 0 + D.common x 1 • D.w 1)
    (int : ∀ i, ∃ z : ℤ, D.common x i = (z : ℚ)) :
    ∃ η : ℤˣ, 1 < |commonResidualSign_aux_det D x (commonResidualSign_aux_pair D (-η))| := by
  obtain ⟨a,ha⟩ := int 0
  obtain ⟨b,hb⟩ := int 1
  have na : a ≠ 0 := by
    rintro rfl
    exact hx₁ (Submodule.mem_span_singleton.mpr ⟨_,by simpa [ha] using expand.symm⟩)
  have nb : b ≠ 0 := by
    rintro rfl
    exact hx₀ (Submodule.mem_span_singleton.mpr ⟨_,by simpa [hb] using expand.symm⟩)
  have hit : ∃ η : ℤˣ, 1 < |a * (↑(-η) : ℤ) - b| := by
    by_cases h : 1 < |a * (-1) - b|
    · exact ⟨1,by simpa using h⟩
    refine ⟨-1,?_⟩
    simp only [neg_neg,Units.val_one,mul_one]
    rw [not_lt,abs_le] at h
    simp only [mul_neg,mul_one] at h
    rw [← not_le,abs_le]
    omega
  obtain ⟨η,hη⟩ := hit
  refine ⟨η,?_⟩
  rw [commonResidualSign_aux_det,(commonResidualSign_aux_diag D _).1,
    (commonResidualSign_aux_diag D _).2,mul_one,ha,hb]
  exact_mod_cast hη

end
end GroupOptimization.DeltaModularIP
end
