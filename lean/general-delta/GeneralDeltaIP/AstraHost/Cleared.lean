import GeneralDeltaIP.AstraHost.Config

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The normalized private block and its terminal readings -/

open findingSeparation_aux_search Circuits
open TrimodularIP.Toolkit (null_iff)

variable {v m : ℕ}

def edge (i j : Fin m) : Fin m → ℤ := Pi.single i 1 - Pi.single j 1

def Arrow (x : Fin m → ℤ) := x = 0 ∨ ∃ i j, x = edge i j

namespace Block

variable (B : Block v m)

abbrev q := (overQ B.M).rank
abbrev F := frame B.M ∅
abbrev norm := Pivots.normalized B.F
def cleared := B.P - B.P.submatrix id B.F.I * B.norm
def reading := B.Dᵀ * B.cleared

theorem ntu : B.norm.IsTotallyUnimodular := Pivots.representingSeparation_aux_tu B.F B.tu
theorem normalized : B.norm.submatrix id B.F.I = 1 :=
  Pivots.representingSeparation_aux_picked _ B.tu

theorem sameNull : Circuits.null B.norm = Circuits.null B.M := by
  ext x
  exact (Pivots.representingSeparation_aux_kernel B.F ℝ B.tu x).symm

theorem sameKernel (x : Fin B.n → ℚ) :
    overQ B.norm *ᵥ x = 0 ↔ overQ B.M *ᵥ x = 0 :=
  (Pivots.representingSeparation_aux_kernel B.F ℚ B.tu x).symm

theorem clear : B.cleared.submatrix id B.F.I = 0 := by
  change B.P.submatrix id B.F.I - (B.P.submatrix id B.F.I * B.norm).submatrix id B.F.I = 0
  rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,B.normalized,
    submatrix_id_id,Matrix.mul_one,sub_self]

theorem read_zero : B.reading.submatrix id B.F.I = 0 := by
  rw [reading,Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,B.clear,Matrix.mul_zero]

theorem clear_circuit {z} (h : Circuits.Circuit (Circuits.null B.norm) z) :
    B.cleared *ᵥ z = B.P *ᵥ z := by
  rw [cleared,sub_mulVec,← mulVec_mulVec,null_iff.mp h.elementary.mem,mulVec_zero,sub_zero]

theorem emit {z} (h : Circuits.Circuit (Circuits.null B.norm) z) :
    B.cleared *ᵥ z = 0 ∨ ∃ i j, B.cleared *ᵥ z = B.D *ᵥ edge i j := by
  rw [B.clear_circuit h]
  rw [B.sameNull] at h
  simpa [edge,mulVec_sub,mulVec_single_one] using B.exports z h

theorem image {x : Fin v → ℤ} (h : x = 0 ∨ ∃ i j, x = B.D *ᵥ edge i j) :
    Arrow (B.Dᵀ *ᵥ x) ∧ B.D *ᵥ B.Dᵀ *ᵥ x = x := by
  rcases h with rfl | ⟨i,j,rfl⟩
  · simp [Arrow]
  have he : B.Dᵀ *ᵥ B.D *ᵥ edge i j = edge i j := by rw [mulVec_mulVec,B.signs.left,one_mulVec]
  rw [he]
  exact ⟨.inr ⟨i,j,rfl⟩,rfl⟩

theorem read_circuit {z} (h : Circuits.Circuit (Circuits.null B.norm) z) :
    Arrow (B.reading *ᵥ z) := by
  rw [reading,← mulVec_mulVec]
  exact (B.image (B.emit h)).1

theorem image_col (j : Fin B.n) : Arrow (B.reading.col j) ∧ B.D *ᵥ B.reading.col j = B.cleared.col j := by
  rw [reading,col_mul_eq_mulVec_col]
  apply B.image
  rcases zero_off B.ntu B.normalized B.clear j with h|⟨z,hz,_,e⟩
  · exact .inl h
  rw [← e]
  exact B.emit hz

theorem read (x : Fin B.n → ℚ) (h : overQ B.M *ᵥ x = 0) :
    overQ B.D *ᵥ overQ B.reading *ᵥ x = overQ B.P *ᵥ x := by
  have e : B.D * B.reading = B.cleared := by ext i j; exact congrFun (B.image_col j).2 i
  have sub : overQ B.cleared = overQ B.P - overQ (B.P.submatrix id B.F.I * B.norm) := by
    ext; simp [cleared,overQ]
  rw [mulVec_mulVec,← mapZ,e,sub,mapZ,sub_mulVec,← mulVec_mulVec,
    (B.sameKernel x).mpr h,mulVec_zero,sub_zero]

theorem balanced (x : Fin B.n → ℚ) : ∑ i, (overQ B.reading *ᵥ x) i = 0 := by
  have z (j : Fin B.n) : ∑ i, (overQ B.reading) i j = 0 := by
    have h : ∑ i, B.reading.col j i = 0 := by
      rcases (B.image_col j).1 with h|⟨k,l,h⟩
      · rw [h]; simp
      rw [h]
      simp [edge,Finset.sum_sub_distrib]
    change ∑ i, (B.reading.col j i : ℚ) = 0
    exact_mod_cast h
  simp only [mulVec,dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,z]

theorem rel_iff (x : Fin B.n → ℚ) (ξ : Fin m → ℚ) :
    B.rel x ξ ↔ overQ B.norm *ᵥ x = 0 ∧ overQ B.reading *ᵥ x = ξ := by
  rw [rel,B.sameKernel]
  apply and_congr_right
  intro h
  rw [← B.read x h,B.signs.inj.eq_iff]

theorem unique (x : Fin B.n → ℚ) (h : overQ B.M *ᵥ x = 0) :
    ∃! ξ, (∑ j, ξ j = 0) ∧ B.rel x ξ := by
  simp_rw [B.rel_iff]
  exact ⟨_,⟨B.balanced x,(B.sameKernel x).mpr h,rfl⟩,fun _ g ↦ g.2.2.symm⟩

end Block

end GroupOptimization.GeneralDeltaIP.Astra.Host
