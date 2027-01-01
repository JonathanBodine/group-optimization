import GeneralDeltaIP.Paper2.CommonIndex

/-! # The binomial bound with the lattice index on both sides -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)} [Fintype ι]

open Intersection

namespace Joint
variable {h a b : ℕ} (U : Joint L R h a b)

def cap (L R : Submodule ℚ (ι → ℚ)) (a b : ℕ) : ℕ :=
  (a+b).choose a * rho L * rho R

theorem laplace (I : Fin h → ι) (J : Fin a ⊕ Fin b → ι)
    (ne : ((display U.z).submatrix id I).det ≠ 0) :
    |((display U.z).submatrix id I).det| * |(U.T.submatrix id (Sum.elim I J)).det| ≤
      (cap L R a b : ℚ) := by
  have t := shared_bound (display U.z) (tail U.x) (tail U.y) I J (rho L) (rho R)
    (by positivity) (by positivity) ne
    (by rw [decompose U.z U.x U.hx]; exact display_bound U.x)
    (by rw [decompose U.z U.y U.hy]; exact display_bound U.y)
  simpa only [T,cap,Fintype.card_fin,Nat.cast_mul] using t

include U in
theorem inf_bound : index L R * rho (L ⊓ R) ≤ cap L R a b := by
  obtain ⟨I,hi⟩ := attains U.z
  have he : |((display U.z).submatrix id I).det| = (rho (L ⊓ R) : ℚ) := by
    rw [display_det,hi]
  have nz : ((display U.z).submatrix id I).det ≠ 0 := by
    apply abs_pos.mp
    rw [he]
    exact_mod_cast rho_pos _
  obtain ⟨J,hj⟩ := extend_pivot (display U.z) (fromRows (tail U.x) (tail U.y)) I nz U.independent
  have hv := (mul_le_mul_of_nonneg_left (U.lower (I := Sum.elim I J) hj)
    (abs_nonneg _)).trans (U.laplace I J nz)
  rw [he,mul_comm] at hv
  exact_mod_cast hv

/-- A nonsingular joint pivot may be reordered to begin with a pivot of the common rows. -/
theorem reorder (e : Idx h a b → ι) (nz : (U.T.submatrix id e).det ≠ 0) :
    ∃ I J, ((display U.z).submatrix id I).det ≠ 0 ∧
      |(U.T.submatrix id (Sum.elim I J)).det| = |(U.T.submatrix id e).det| := by
  let Z := (display U.z).submatrix id e
  let X := (fromRows (tail U.x) (tail U.y)).submatrix id e
  have he : fromRows Z X = U.T.submatrix id e := by ext (i|i) j <;> rfl
  have li : LinearIndependent ℚ (fromRows Z X).row :=
    linearIndependent_rows_of_det_ne_zero (by rwa [he])
  have iz : LinearIndependent ℚ Z.row := li.comp Sum.inl Sum.inl_injective
  obtain ⟨I,hI⟩ := (MinorBounds.independent_iff_square Zᵀ).mp iz
  rw [← transpose_submatrix,det_transpose] at hI
  obtain ⟨J,hJ⟩ := extend_pivot Z X I hI li
  let g := Sum.elim I J
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    exact hJ (det_zero_of_column_eq ne fun t ↦ congrArg (fromRows Z X t) eq)
  let π : Equiv.Perm (Idx h a b) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨e ∘ I,e ∘ J,hI,?_⟩
  have ee : U.T.submatrix id (Sum.elim (e ∘ I) (e ∘ J)) =
      (U.T.submatrix id e).submatrix id π := by
    ext i (j|j) <;> rfl
  rw [ee,det_permute',abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [h]

include U in
theorem sup_bound : index L R * rho (L ⊔ R) ≤ cap L R a b := by
  obtain ⟨e,h⟩ := attains U.basis
  have he : |(U.T.submatrix id e).det| = (index L R : ℚ) * rho (L ⊔ R) := by
    rw [U.scale,display_det,h]
  have nz : (U.T.submatrix id e).det ≠ 0 := by
    apply abs_pos.mp
    rw [he]
    exact mul_pos (by exact_mod_cast U.positive) (by exact_mod_cast rho_pos _)
  obtain ⟨I,J,hI,eq⟩ := U.reorder e nz
  have lb : 1 ≤ |((display U.z).submatrix id I).det| := by
    have e' := abs_pos.mpr hI
    rw [display_det] at e' ⊢
    by_contra! lt
    simp [Nat.cast_lt_one.mp lt] at e'
  have hh := (le_mul_of_one_le_left (abs_nonneg _) lb).trans (U.laplace I J hI)
  rw [eq,he] at hh
  exact_mod_cast hh

end Joint

theorem magnitudes : Magnitudes := by
  intro ι _ L R
  obtain ⟨_,⟨U⟩⟩ := joint L R
  refine ⟨Nat.finite_of_card_ne_zero U.positive.ne',?_⟩
  rw [max_def]
  split
  · exact U.sup_bound
  · exact U.inf_bound

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
