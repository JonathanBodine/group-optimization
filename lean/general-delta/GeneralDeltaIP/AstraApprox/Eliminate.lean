import GeneralDeltaChallenges.AstraTest
import GeneralDeltaIP.Paper4.Ports

/-! # Reducing the terminal test to the columns after elimination -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortMinor PortSign Schur

variable {E F R : Type} {r m : ℕ}


def Units [Fintype R] [DecidableEq R] (M : Matrix R E ℚ) :=
  ∀ d ∈ magnitudes M, d = 1

theorem units_det [Fintype R] [DecidableEq R] {M : Matrix R E ℚ} :
    Units M ↔ ∀ f : R → E, (M.submatrix id f).det ∈ Set.range SignType.cast := by
  constructor
  · intro h f
    by_cases z : (M.submatrix id f).det = 0
    · exact ⟨0,z.symm⟩
    have u := h _ ⟨abs_ne_zero.mpr z,f,rfl⟩
    rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp u with u|u
    · exact ⟨1,u.symm⟩
    exact ⟨-1,by simpa using u.symm⟩
  rintro h _ ⟨ne,f,rfl⟩
  obtain ⟨s,eq⟩ := h f
  rw [← eq] at ne ⊢
  cases s <;> norm_num at *

theorem of_tu [Fintype R] [DecidableEq R] {M : Matrix R E ℚ}
    (tu : M.IsTotallyUnimodular) : Units M :=
  units_det.mpr fun f ↦ (isTotallyUnimodular_iff_fintype _).mp tu R id f

theorem of_unit [Fintype R] [DecidableEq R] {M : Matrix R E ℚ}
    {I : R → E} (basis : M.submatrix id I = 1) (u : Units M) : M.IsTotallyUnimodular := by
  let e := (Fintype.equivFin R).symm
  have h : (M.submatrix e id).submatrix id (I ∘ e) = 1 := by
    have eq : (M.submatrix e id).submatrix id (I ∘ e) =
        (M.submatrix id I).submatrix e e := rfl
    rw [eq,basis]
    ext; simp [Matrix.one_apply]
  have tu : (M.submatrix e id).IsTotallyUnimodular := by
    apply Saturation.isTotallyUnimodular_of_identity h
    intro f
    have t := units_det.mp u (f ∘ e.symm)
    rw [← det_submatrix_equiv_self e] at t
    simpa [submatrix_submatrix,Function.comp_def] using t
  simpa [submatrix_submatrix] using tu.submatrix e.symm id

theorem change_rows [Fintype R] [DecidableEq R] [Fintype F] [DecidableEq F]
    (M : Matrix R E ℚ) (e : F ≃ R) : Units (M.submatrix e id) ↔ Units M := by
  rw [units_det,units_det]
  constructor
  · intro h f
    rw [← det_submatrix_equiv_self e]
    exact h (f ∘ e)
  intro h f
  have t := h (f ∘ e.symm)
  rw [← det_submatrix_equiv_self e] at t
  simpa [submatrix_submatrix,Function.comp_def] using t

def marker (r : ℕ) : Matrix (Fin r ⊕ Fin 0) (Marker r) ℚ :=
  (J r).submatrix (Equiv.sumEmpty _ _) id

theorem elimination {T : Matrix (Fin m) E ℚ} (A : Matrix (Fin r) E ℚ)
    (hT : unitFull T) :
    Units (extension T A) ↔ ∀ I, basisAt T I → Units ((residual T A I).fromCols (J r)) := by
  let e := Equiv.sumEmpty (Fin r) (Fin 0)
  have ex : (extension T A).submatrix (Equiv.sumCongr (Equiv.refl _) e) id =
      Schur.block T A (marker r) := by
    ext (i|i|i) (j|j) <;> first | rfl | exact Fin.elim0 i
  have red (I) : ((residual T A I).fromCols (J r)).submatrix e id =
      remaining T A (marker r) I := by
    ext (i|i) (j|j) <;> first | rfl | exact Fin.elim0 i
  rw [← change_rows _ (Equiv.sumCongr (Equiv.refl _) e),ex]
  constructor
  · intro h I hi
    rw [← change_rows _ e,red]
    exact fun d hd ↦ h d ((mem_magnitudes_iff hT _ _ _).mpr ⟨I,hi,hd⟩)
  intro h d hd
  obtain ⟨I,hi,t⟩ := (mem_magnitudes_iff hT _ _ _).mp hd
  have p := h I hi
  rw [← change_rows _ e,red] at p
  exact p d t

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal
