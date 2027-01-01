import GeneralDeltaIP.Paper6.SignedUpper
import GeneralDeltaIP.PortSubstitute.Reduce
import GeneralDeltaIP.PortIntegral.Results
import GeneralDeltaIP.PortFundamental.Results
import GeneralDeltaIP.PortClear.Results
import GeneralDeltaIP.PortVolumes.Results
import GeneralDeltaIP.Schur.Selection
import GeneralDeltaIP.Cap.Duality

/-! # Bounding private extensions before arity reduction

In a nonsingular minor the chosen private basis has determinant ±1.
Each nonzero residual column is the image of a fundamental circuit.
Consequently this minor is already realized in the signed catalogue.
Only containment is needed here, since a listed pair may be unused. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra Schur PortMinor

open private unit_of_tu from GeneralDeltaIP.PortIntegral.Results

variable {h t n p m s : ℕ}

private theorem removePrivate (M : Mat ℤ h n) (P : Mat ℤ t n) (tu : M.IsTotallyUnimodular)
    {d : ℚ} (hd : d ∈ magnitudes ((overQ M).fromRows (overQ P))) :
    ∃ I, basisAt (overQ M) I ∧ d ∈ magnitudes (residual (overQ M) (overQ P) I) := by
  let e : (Fin t ⊕ Fin 0) ≃ Fin t := Equiv.sumEmpty _ _
  let r := Equiv.sumCongr (Equiv.refl (Fin h)) e
  let c : (Fin n ⊕ Fin 0) ≃ Fin n := Equiv.sumEmpty _ _
  let C : Matrix (Fin t ⊕ Fin 0) (Fin 0) ℚ := 0
  have left : ((overQ M).fromRows (overQ P)).submatrix r c =
      block (overQ M) (overQ P) C := by
    ext (i|i|i) (j|j) <;> first | rfl | exact Fin.elim0 j | exact Fin.elim0 i
  have htu : unitFull (overQ M) := unit_of_tu tu
  rw [← permute _ r c,left,mem_magnitudes_iff htu] at hd
  obtain ⟨I,hi,hd⟩ := hd
  have right : (residual (overQ M) (overQ P) I).submatrix e c =
      remaining (overQ M) (overQ P) C I := by
    ext (i|i) (j|j) <;> first | rfl | exact Fin.elim0 j | exact Fin.elim0 i
  rw [← right,permute] at hd
  exact ⟨I,hi,hd⟩

theorem SignedPresentation.contained {B : Mat ℤ p n} (W : SignedPresentation B s) :
    magnitudes (overQ B) ⊆ magnitudes (overQ W.L)ᵀ := by
  intro d hd
  have showRows : overQ B = ((overQ W.M).fromRows (overQ W.P)).submatrix W.rows
      (Equiv.refl (Fin n)) := by
    conv_lhs => rw [W.split]
    ext i j
    simp only [overQ,Matrix.map_apply,submatrix_apply]
    cases W.rows i <;> rfl
  rw [showRows,permute] at hd
  obtain ⟨I,hi,nz,J,hj⟩ := removePrivate W.M W.P W.tu hd
  obtain ⟨zero,_,emit⟩ := PortMinor.clear (overQ W.M) (overQ W.P) I hi
  let R := residual (overQ W.M) (overQ W.P) I
  have labels (j) : permits (Set.range (overQ W.L)ᵀ.col) (R.col j) := by
    by_cases hj : j ∈ Set.range I
    · obtain ⟨i,rfl⟩ := hj
      exact Or.inl (zero i)
    obtain ⟨x,hx,on⟩ := fundamental (overQ W.M) I hi j hj
    unfold R
    rw [emit j x hx.1 on]
    exact W.coherent x hx ⟨j,on.1⟩
  rw [← volumeRange,← hj]
  have det : (R.submatrix id J).det ≠ 0 := abs_ne_zero.mp (hj.trans_ne nz)
  exact permitted det fun k ↦ labels (J k)

private theorem magnitude_iff (A : Mat ℤ p n) {d : ℕ} :
    (d : ℚ) ∈ magnitudes (overQ A) ↔ d ≠ 0 ∧ ∃ I, Cap.magnitude A I = d := by
  have eq (I : Fin p → Fin n) :
      |((overQ A).submatrix id I).det| = (Cap.magnitude A I : ℚ) := by
    rw [Cap.magnitude,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact congrArg abs (Int.cast_det (A.submatrix id I)).symm
  simp only [magnitudes,Set.mem_ofPred_eq,Nat.cast_ne_zero,eq,Nat.cast_inj]

theorem SignedPresentation.minor {B : Mat ℤ p n} (W : SignedPresentation B s)
    (I : Fin p → Fin n) : Cap.magnitude B I ≤ 2^s := by
  by_cases nz : Cap.magnitude B I = 0
  · simp [nz]
  have image := W.contained ((magnitude_iff B).mpr ⟨nz,I,rfl⟩)
  change ((Cap.magnitude B I : ℕ) : ℚ) ∈ magnitudes (overQ W.Lᵀ) at image
  obtain ⟨_,J,eq⟩ := (magnitude_iff _).mp image
  exact eq ▸ catalogueBound W.L W.simple W.packing J

theorem signedCap : SignedCap := by
  intro n p s B W
  have cap : Cap.AtMost (Cap.rowSpace B) (2^s) := by
    refine ⟨p,B,⟨W.full,rfl⟩,fun I ↦ ?_⟩
    exact (Nat.div_le_self _ _).trans (W.minor I)
  exact ⟨cap,Cap.dual_rowSpace B ▸ Cap.atMost_dual_iff.mpr cap⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
