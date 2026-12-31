import GeneralDeltaChallenges.SignRegular
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.RankError.Chart

/-! # Regularity recognition on the computed binary coordinate basis -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Matrix BinaryCode GroupConstrainedIP

variable {r n : ℕ}

theorem order_bijective (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Function.Bijective (fun x : space A ↦ x.val ∘ order A) := by
  obtain ⟨span,pivot,_⟩ := basisResult A
  have read (c : Fin (keys A).card → ZMod 2) : (c ᵥ* basis A) ∘ order A = c := by
    change c ᵥ* (basis A).submatrix id (order A) = c
    rw [pivot,vecMul_one]
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    rw [← span,mem_space_iff] at hx hy
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    change (c ᵥ* basis A) ∘ order A = (d ᵥ* basis A) ∘ order A → _
    rw [read,read]
    rintro rfl
    rfl
  intro c
  have hc : c ᵥ* basis A ∈ space A := by
    rw [← span,mem_space_iff]
    exact ⟨c,rfl⟩
  exact ⟨⟨_,hc⟩,read c⟩

theorem atBasis : AtBasis := by
  intro r n A
  obtain ⟨span,pivot,_⟩ := basisResult A
  constructor
  · intro reg
    have bij := order_bijective A
    obtain ⟨T,tu,eye,rows⟩ := RankError.regular_chart (order A) reg bij
    refine ⟨T,tu,?_⟩
    let U := T.map (Int.castRingHom (ZMod 2))
    have rowU (i) : U.row i ∈ space A := by
      rw [← rows]
      exact Submodule.subset_span ⟨i,rfl⟩
    have rowB (i) : (basis A).row i ∈ space A := by
      rw [← span]
      exact Submodule.subset_span ⟨i,rfl⟩
    have same (i) : U.row i = (basis A).row i := by
      refine congrArg Subtype.val (bij.1 (a₁ := ⟨_,rowU i⟩) (a₂ := ⟨_,rowB i⟩) ?_)
      funext j
      change ((T.submatrix id (order A) i j : ℤ) : ZMod 2) =
        (basis A).submatrix id (order A) i j
      rw [eye,pivot]
      simp [Matrix.one_apply]
    exact Matrix.ext fun i j ↦ congrFun (same i) j
  rintro ⟨T,tu,eq⟩
  refine ⟨_,T,tu,?_⟩
  rw [Binary.rowSpace,eq]
  exact span

theorem witness_ok_of (s : Signing) : Witness := by
  intro r n A
  constructor
  · intro reg
    obtain ⟨span,pivot,_⟩ := basisResult A
    obtain ⟨eq,_,tu⟩ := s (basis A)
    have odd : ¬ 2 ∣ Cap.magnitude (witness A) (order A) := by
      rw [Saturation.odd_magnitude_iff,witness,eq,pivot,det_one]
      exact one_ne_zero
    refine ⟨tu.mp ((atBasis A).mp reg),?_,?_⟩
    · refine (MinorBounds.independent_iff_square (overQ (witness A))ᵀ).mpr ⟨order A,?_⟩
      rw [← transpose_submatrix,det_transpose]
      have nz : Cap.magnitude (witness A) (order A) ≠ 0 := fun h ↦ odd (h.symm ▸ dvd_zero _)
      have cast : (((witness A).submatrix id (order A)).det : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp nz)
      rw [Int.cast_det] at cast
      exact cast
    rw [Binary.rowSpace,witness,eq]
    exact span
  exact fun h ↦ ⟨_,witness A,h.1,h.2.2⟩

end GroupOptimization.GeneralDeltaIP.SignTable
